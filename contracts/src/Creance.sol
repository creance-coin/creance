// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

/// @title Creance, in Solidity
/// @notice The same rules as the Lean program, written for reading. The tests run the two side by side.
contract Creance {
    string public constant name = "Creance";
    string public constant symbol = "CREA";
    string public constant version = "1";
    /// @notice One coin is 0.00001 ether. The smallest unit of each is the same: one wei.
    uint8 public constant decimals = 13;

    struct Line {
        address keeper; // who holds the line, or nobody
        uint256 limit; // the most this account can pay out in a day
        uint256 day; // the last day it paid, counted from 1970 in UTC
        uint256 spent; // what it paid out that day
        uint256 turn; // how many times the keeper has acted
    }

    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    mapping(address => mapping(bytes32 => uint256)) public authorizationState;
    mapping(address => Line) public lineOf;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);
    event AuthorizationUsed(address indexed authorizer, bytes32 indexed nonce);
    event LineSet(address indexed agent, address indexed keeper, uint256 perDay);

    bytes32 constant PAY = keccak256(
        "TransferWithAuthorization(address from,address to,uint256 value,uint256 validAfter,uint256 validBefore,bytes32 nonce)"
    );
    bytes32 constant TIE = keccak256("Tie(address agent,address keeper)");

    // Ether in and out

    receive() external payable {
        credit(msg.sender);
    }

    function deposit() external payable returns (bool) {
        return credit(msg.sender);
    }

    function depositTo(address to) external payable returns (bool) {
        require(good(to), "bad payee");
        return credit(to);
    }

    function withdraw(uint256 amount) external returns (bool) {
        return pay(msg.sender, address(0), amount);
    }

    function totalSupply() external view returns (uint256) {
        return address(this).balance;
    }

    // Paying

    function transfer(address to, uint256 amount) external returns (bool) {
        require(good(to), "bad payee");
        return pay(msg.sender, to, amount);
    }

    function approve(address spender, uint256 amount) external returns (bool) {
        allowance[msg.sender][spender] = amount;
        emit Approval(msg.sender, spender, amount);
        return true;
    }

    function transferFrom(address from, address to, uint256 amount) external returns (bool) {
        require(good(to), "bad payee");
        uint256 allowed = allowance[from][msg.sender];
        if (from != msg.sender && allowed != type(uint256).max) {
            require(amount <= allowed, "allowance too low");
            allowance[from][msg.sender] = allowed - amount;
        }
        return pay(from, to, amount);
    }

    /// @notice A signed payment (EIP-3009). Anyone can hand it in, and x402 services do.
    function transferWithAuthorization(
        address from,
        address to,
        uint256 value,
        uint256 validAfter,
        uint256 validBefore,
        bytes32 nonce,
        uint8 v,
        bytes32 r,
        bytes32 s
    ) external returns (bool) {
        require(block.timestamp > validAfter && block.timestamp < validBefore, "too early or too late");
        require(good(to), "bad payee");
        require(authorizationState[from][nonce] == 0, "already used");
        authorizationState[from][nonce] = 1;
        require(
            signed(from, keccak256(abi.encode(PAY, from, to, value, validAfter, validBefore, nonce)), v, r, s),
            "bad signature"
        );
        emit AuthorizationUsed(from, nonce);
        return pay(from, to, value);
    }

    // The line

    /// @notice Put an agent on your line. The agent signs `Tie(agent, you)`. It can have one keeper, for good.
    function tie(address agent, uint256 perDay, uint8 v, bytes32 r, bytes32 s) external returns (bool) {
        require(lineOf[agent].keeper == address(0), "already on a line");
        require(signed(agent, keccak256(abi.encode(TIE, agent, msg.sender)), v, r, s), "bad signature");
        lineOf[agent].keeper = msg.sender;
        return set(agent, perDay);
    }

    /// @notice Set the most your agent can pay out in a day.
    function line(address agent, uint256 perDay) external returns (bool) {
        require(mine(agent), "not your line");
        return set(agent, perDay);
    }

    /// @notice Stop your agent and take everything back.
    function recall(address agent) external returns (bool) {
        require(mine(agent), "not your line");
        set(agent, 0);
        return move(agent, msg.sender, balanceOf[agent]);
    }

    function DOMAIN_SEPARATOR() public view returns (bytes32) {
        return keccak256(
            abi.encode(
                keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"),
                keccak256(bytes(name)),
                keccak256(bytes(version)),
                block.chainid,
                address(this)
            )
        );
    }

    // Inside

    function good(address to) internal view returns (bool) {
        return to != address(0) && to != address(this);
    }

    function mine(address agent) internal view returns (bool) {
        return msg.sender != address(0) && lineOf[agent].keeper == msg.sender;
    }

    function signed(address who, bytes32 message, uint8 v, bytes32 r, bytes32 s) internal view returns (bool) {
        address by = ecrecover(keccak256(abi.encodePacked("\x19\x01", DOMAIN_SEPARATOR(), message)), v, r, s);
        return by != address(0) && by == who;
    }

    function credit(address to) internal returns (bool) {
        balanceOf[to] += msg.value;
        emit Transfer(address(0), to, msg.value);
        return true;
    }

    function set(address agent, uint256 perDay) internal returns (bool) {
        Line storage l = lineOf[agent];
        l.limit = perDay;
        l.day = block.timestamp / 1 days;
        l.spent = 0;
        if (l.turn < type(uint256).max) l.turn += 1;
        emit LineSet(agent, l.keeper, perDay);
        return true;
    }

    /// The only way coins leave an account, apart from its keeper calling them back.
    function pay(address from, address to, uint256 amount) internal returns (bool) {
        Line storage l = lineOf[from];
        if (l.keeper != address(0)) {
            uint256 today = block.timestamp / 1 days;
            if (today > l.day) (l.day, l.spent) = (today, 0);
            require(amount <= l.limit - l.spent, "over the line");
            l.spent += amount;
        }
        return move(from, to, amount);
    }

    function move(address from, address to, uint256 amount) internal returns (bool) {
        require(amount <= balanceOf[from], "balance too low");
        unchecked {
            balanceOf[from] -= amount;
            emit Transfer(from, to, amount);
            if (to == address(0)) {
                (bool ok,) = from.call{value: amount}("");
                require(ok, "ether not taken");
            } else {
                balanceOf[to] += amount;
            }
        }
        return true;
    }
}
