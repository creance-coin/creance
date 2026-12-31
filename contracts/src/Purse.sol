// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

interface Dollar {
    function DOMAIN_SEPARATOR() external view returns (bytes32);
    function balanceOf(address) external view returns (uint256);
    function transfer(address, uint256) external returns (bool);
}

/// @title A purse of USDC for an agent
/// @notice The keeper says how many payments the agent may make in a day, and the most each can be.
/// The agent signs ordinary USDC payments with the purse as the payer. Every payment has a number for
/// its day, and USDC takes each number once, so there is nothing here to count or to reset.
contract Purse {
    Dollar public immutable dollar;
    address public immutable keeper;
    address public immutable agent;

    /// @notice How many payments the agent can make in a day.
    uint32 public payments;
    /// @notice The most one payment can be, in millionths of a dollar.
    uint192 public most;

    event LineSet(uint32 payments, uint192 most);

    bytes32 constant PAY = keccak256(
        "TransferWithAuthorization(address from,address to,uint256 value,uint256 validAfter,uint256 validBefore,bytes32 nonce)"
    );

    struct Payment {
        address to;
        uint256 value;
        uint256 validAfter;
        uint256 validBefore;
        bytes32 nonce;
        uint8 v;
        bytes32 r;
        bytes32 s;
    }

    constructor(Dollar dollar_, address keeper_, address agent_, uint32 payments_, uint192 most_) {
        require(agent_ != address(0) && keeper_ != address(0));
        (dollar, keeper, agent) = (dollar_, keeper_, agent_);
        set(payments_, most_);
    }

    /// @notice The nonce of payment number `i` on a day. Days are counted from 1970 in UTC, payments from 0.
    function nonceOf(uint256 day, uint256 i) public pure returns (bytes32) {
        return bytes32(day << 32 | i);
    }

    /// @notice USDC asks this before it moves the purse's money (ERC-1271).
    /// @param signature The payment, then the agent's signature of it, ABI encoded.
    function isValidSignature(bytes32 hash, bytes calldata signature) external view returns (bytes4) {
        Payment memory p = abi.decode(signature, (Payment));
        uint256 number = uint256(p.nonce);
        bytes32 message =
            keccak256(abi.encode(PAY, address(this), p.to, p.value, p.validAfter, p.validBefore, p.nonce));
        bool ok = number >> 32 == block.timestamp / 1 days && uint32(number) < payments && p.value <= most
            && hash == keccak256(abi.encodePacked("\x19\x01", dollar.DOMAIN_SEPARATOR(), message))
            && ecrecover(hash, p.v, p.r, p.s) == agent;
        return ok ? this.isValidSignature.selector : bytes4(0xffffffff);
    }

    /// @notice Change the line. It counts at once, for today as well.
    function line(uint32 payments_, uint192 most_) external {
        require(msg.sender == keeper, "not your line");
        set(payments_, most_);
    }

    /// @notice Stop the agent and take back all of a token, dollars or any other.
    function recall(Dollar token) external {
        require(msg.sender == keeper, "not your line");
        set(0, 0);
        (bool ok, bytes memory out) =
            address(token).call(abi.encodeCall(Dollar.transfer, (keeper, token.balanceOf(address(this)))));
        require(ok && (out.length == 0 || abi.decode(out, (bool))), "not sent");
    }

    function set(uint32 payments_, uint192 most_) internal {
        (payments, most) = (payments_, most_);
        emit LineSet(payments_, most_);
    }
}

/// @title Opens purses
contract Purses {
    event Opened(address indexed purse, address indexed keeper, address indexed agent);

    mapping(address keeper => Purse[]) held;

    /// @notice Every purse a keeper has opened, oldest first.
    function pursesOf(address keeper) external view returns (Purse[] memory) {
        return held[keeper];
    }

    /// @notice Open a purse. Whoever calls this is the keeper.
    /// @dev The purse's address is worked out from everything given here and the keeper, so nobody else's
    /// purse can ever sit at it. Use another salt to open a second one just like it.
    function open(Dollar dollar, address agent, uint32 payments, uint192 most, bytes32 salt)
        external
        returns (Purse purse)
    {
        purse = new Purse{salt: salt}(dollar, msg.sender, agent, payments, most);
        held[msg.sender].push(purse);
        emit Opened(address(purse), msg.sender, agent);
    }
}
