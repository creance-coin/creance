// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

import {Creance} from "../src/Creance.sol";

interface Vm {
    function addr(uint256) external pure returns (address);
    function sign(uint256, bytes32) external pure returns (uint8, bytes32, bytes32);
    function etch(address, bytes calldata) external;
    function deal(address, uint256) external;
    function prank(address) external;
    function warp(uint256) external;
    function readFile(string calldata) external view returns (string memory);
    function parseBytes(string calldata) external pure returns (bytes memory);
    function expectRevert() external;
}

/// Takes ether only while `open`, and can call back into the coin when paid.
contract Payee {
    Creance coin;
    bytes back;
    bool public open = true;

    constructor(Creance c) {
        coin = c;
    }

    function set(bool o, bytes calldata b) external {
        open = o;
        back = b;
    }

    function go(bytes calldata data, uint256 value) external payable returns (bool ok) {
        (ok,) = address(coin).call{value: value}(data);
    }

    receive() external payable {
        require(open);
        if (back.length > 0) {
            bytes memory b = back;
            delete back;
            (bool ok,) = address(coin).call(b);
            ok;
        }
    }
}

contract CreanceTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    Creance constant deployed = Creance(payable(address(0xC0FFEe0000000000000000000000000000000001)));
    Creance twin;

    bytes32 constant PAY = keccak256(
        "TransferWithAuthorization(address from,address to,uint256 value,uint256 validAfter,uint256 validBefore,bytes32 nonce)"
    );
    bytes32 constant TIE = keccak256("Tie(address agent,address keeper)");
    uint256 constant ACTORS = 5;

    function setUp() public {
        vm.etch(address(deployed), vm.parseBytes(vm.readFile("coin.hex")));
        twin = new Creance();
        vm.warp(1_800_000_000);
        for (uint256 i; i < ACTORS; i++) vm.deal(actor(i), 1000 ether);
    }

    function actor(uint256 i) internal pure returns (address) {
        return vm.addr(key(i));
    }

    function key(uint256 i) internal pure returns (uint256) {
        return 0xA11CE + (i % ACTORS);
    }

    function sign(Creance c, uint256 k, bytes32 message) internal view returns (uint8, bytes32, bytes32) {
        return vm.sign(k, keccak256(abi.encodePacked("\x19\x01", c.DOMAIN_SEPARATOR(), message)));
    }

    /// Sends the same call to both and wants the same answer.
    function both(address from, uint256 value, bytes memory a, bytes memory b) internal returns (bool) {
        vm.prank(from);
        (bool okA, bytes memory outA) = address(deployed).call{value: value}(a);
        vm.prank(from);
        (bool okB, bytes memory outB) = address(twin).call{value: value}(b);
        require(okA == okB, "one passed and one failed");
        if (okA && b.length > 0) require(keccak256(outA) == keccak256(outB), "different answers");
        return okA;
    }

    function both(address from, uint256 value, bytes memory a) internal returns (bool) {
        return both(from, value, a, a);
    }

    function same() internal view {
        uint256 total;
        for (uint256 i; i < ACTORS; i++) {
            address a = actor(i);
            require(deployed.balanceOf(a) == twin.balanceOf(a), "balance");
            total += deployed.balanceOf(a);
            (address k, uint256 l, uint256 d, uint256 s, uint256 t) = deployed.lineOf(a);
            (address k2, uint256 l2, uint256 d2, uint256 s2, uint256 t2) = twin.lineOf(a);
            require(k == k2 && l == l2 && d == d2 && s == s2 && t == t2, "line");
            require(s <= l, "over the line");
            for (uint256 j; j < ACTORS; j++) {
                require(deployed.allowance(a, actor(j)) == twin.allowance(a, actor(j)), "allowance");
            }
        }
        require(total <= address(deployed).balance, "not backed");
        require(address(deployed).balance == address(twin).balance, "ether");
    }

    function step(uint256 r) internal returns (uint256 kind, bool ok) {
        kind = r % 13;
        address me = actor(r >> 8);
        address you = actor(r >> 16);
        address third = actor(r >> 24);
        uint256 x = (r >> 32) % 7 == 0 ? r : (r >> 40) % 1 ether;
        if (kind == 0) ok = both(me, x % 10 ether, "");
        if (kind == 1) ok = both(me, x % 10 ether, abi.encodeCall(Creance.deposit, ()));
        if (kind == 2) ok = both(me, x % 10 ether, abi.encodeCall(Creance.depositTo, (you)));
        if (kind == 3) ok = both(me, 0, abi.encodeCall(Creance.withdraw, (x)));
        if (kind == 4) ok = both(me, 0, abi.encodeCall(Creance.transfer, (you, x)));
        if (kind == 5) ok = both(me, 0, abi.encodeCall(Creance.approve, (you, r % 3 == 0 ? type(uint256).max : x)));
        if (kind == 6) ok = both(me, 0, abi.encodeCall(Creance.transferFrom, (you, third, x)));
        if (kind == 7) {
            bytes[2] memory c;
            for (uint256 i; i < 2; i++) {
                (uint8 v, bytes32 a, bytes32 b) =
                    sign(i == 0 ? deployed : twin, key(r >> 16), keccak256(abi.encode(TIE, you, me)));
                c[i] = abi.encodeCall(Creance.tie, (you, x, v, a, b));
            }
            ok = both(me, 0, c[0], c[1]);
        }
        if (kind == 8) ok = both(me, 0, abi.encodeCall(Creance.line, (you, x)));
        if (kind == 9 && r >> 250 < 16) ok = both(me, 0, abi.encodeCall(Creance.recall, (you)));
        if (kind == 10) vm.warp(block.timestamp + (r >> 60) % 1 days);
        if (kind >= 11) ok = signedPayment(r, me, you, third, x);
    }

    function signedPayment(uint256 r, address me, address you, address third, uint256 x) internal returns (bool) {
        bytes[2] memory c;
        uint256 from = block.timestamp - (r >> 70) % 3;
        uint256 to = block.timestamp + (r >> 80) % 4;
        bytes32 nonce = bytes32((r >> 90) % 8);
        for (uint256 i; i < 2; i++) {
            bytes32 m = keccak256(abi.encode(PAY, you, third, x, from, to, nonce));
            (uint8 v, bytes32 a, bytes32 b) = sign(i == 0 ? deployed : twin, key(r >> 16), m);
            if ((r >> 100) % 9 == 0) v = 0;
            c[i] = abi.encodeCall(Creance.transferWithAuthorization, (you, third, x, from, to, nonce, v, a, b));
        }
        return both(me, 0, c[0], c[1]);
    }

    /// Long random lives, side by side.
    function testFuzz_sameAsTwin(uint256 seed) public {
        for (uint256 i; i < 60; i++) {
            seed = uint256(keccak256(abi.encode(seed)));
            step(seed);
        }
        same();
    }

    /// The random lives are not all refusals: every kind of call goes through somewhere.
    function test_livesReachEverything() public {
        uint256[13] memory went;
        uint256 seed = 1;
        for (uint256 i; i < 3000; i++) {
            seed = uint256(keccak256(abi.encode(seed)));
            (uint256 kind, bool ok) = step(seed);
            if (ok) went[kind]++;
        }
        for (uint256 k; k < 13; k++) require(k == 10 || went[k] >= 5, "a kind of call never went through");
        same();
    }

    function put(uint256 agent, uint256 keeper, uint256 perDay, uint256 coins) internal {
        (uint8 v, bytes32 a, bytes32 b) =
            sign(deployed, key(agent), keccak256(abi.encode(TIE, actor(agent), actor(keeper))));
        vm.prank(actor(keeper));
        deployed.tie(actor(agent), perDay, v, a, b);
        vm.prank(actor(keeper));
        deployed.depositTo{value: coins}(actor(agent));
    }

    function test_readings() public view {
        require(keccak256(bytes(deployed.name())) == keccak256("Creance"));
        require(keccak256(bytes(deployed.symbol())) == keccak256(bytes(twin.symbol())));
        require(keccak256(bytes(deployed.version())) == keccak256("1"));
        require(deployed.decimals() == 13);
    }

    /// Whatever the agent signs, it pays out one day's line and no more.
    function test_agentStopsAtTheLine() public {
        put(1, 0, 100, 1000);
        vm.prank(actor(1));
        deployed.transfer(actor(2), 60);
        vm.prank(actor(1));
        deployed.approve(actor(3), type(uint256).max);
        vm.prank(actor(3));
        deployed.transferFrom(actor(1), actor(3), 40);
        vm.prank(actor(1));
        vm.expectRevert();
        deployed.withdraw(1);
        vm.warp(block.timestamp + 1 days);
        vm.prank(actor(1));
        deployed.withdraw(100);
        require(deployed.balanceOf(actor(1)) == 800);
    }

    function test_recallTakesEverythingAndTheAgentCannotPay() public {
        put(1, 0, 100, 1000);
        vm.prank(actor(0));
        deployed.recall(actor(1));
        require(deployed.balanceOf(actor(1)) == 0 && deployed.balanceOf(actor(0)) == 1000);
        vm.prank(actor(2));
        deployed.depositTo{value: 50}(actor(1));
        vm.warp(block.timestamp + 30 days);
        vm.prank(actor(1));
        vm.expectRevert();
        deployed.transfer(actor(2), 1);
    }

    function test_onlyTheKeeperMovesTheLine() public {
        put(1, 0, 100, 1000);
        vm.prank(actor(1));
        vm.expectRevert();
        deployed.line(actor(1), 1e18);
        vm.prank(actor(2));
        vm.expectRevert();
        deployed.recall(actor(1));
        (uint8 v, bytes32 a, bytes32 b) = sign(deployed, key(1), keccak256(abi.encode(TIE, actor(1), actor(2))));
        vm.prank(actor(2));
        vm.expectRevert();
        deployed.tie(actor(1), 1e18, v, a, b);
    }

    /// WETH takes calls to functions it doesn't have and says nothing. This one fails.
    function test_unknownFunctionsFail() public {
        (bool ok,) = address(deployed).call(hex"d505accf");
        require(!ok);
        (ok,) = address(deployed).call{value: 1}(hex"00");
        require(!ok);
    }

    /// The two addresses people most often lose tokens to.
    function test_noPayingNobodyOrTheContract() public {
        vm.prank(actor(0));
        deployed.deposit{value: 10}();
        vm.prank(actor(0));
        vm.expectRevert();
        deployed.transfer(address(0), 1);
        vm.prank(actor(0));
        vm.expectRevert();
        deployed.transfer(address(deployed), 1);
    }

    function test_callingBackDuringAWithdrawal() public {
        Payee p = new Payee(deployed);
        vm.deal(address(p), 100);
        p.go(abi.encodeCall(Creance.deposit, ()), 100);
        p.set(true, abi.encodeCall(Creance.withdraw, (100)));
        require(p.go(abi.encodeCall(Creance.withdraw, (60)), 0));
        require(deployed.balanceOf(address(p)) == 40 && address(deployed).balance == 40);
        p.set(false, "");
        require(!p.go(abi.encodeCall(Creance.withdraw, (40)), 0));
        require(deployed.balanceOf(address(p)) == 40);
    }

    /// A call that lost its last bytes is refused. Read as it stands, the amount would be a different one.
    function test_shortCalls(uint256 cut) public {
        put(0, 1, 100, 100);
        both(actor(0), 5 ether, abi.encodeCall(Creance.deposit, ()));
        both(actor(1), 5 ether, abi.encodeCall(Creance.deposit, ()));
        address me = actor(1);
        bytes[12] memory c = [
            abi.encodeCall(Creance.transfer, (actor(2), 3)),
            abi.encodeCall(Creance.transferFrom, (me, actor(2), 3)),
            abi.encodeCall(Creance.approve, (actor(2), 3)),
            abi.encodeCall(Creance.withdraw, (256)),
            abi.encodeCall(Creance.depositTo, (actor(2))),
            abi.encodeCall(Creance.line, (actor(0), 256)),
            abi.encodeCall(Creance.recall, (actor(0))),
            abi.encodeCall(Creance.tie, (actor(2), 1, 27, 0, 0)),
            abi.encodeCall(Creance.transferWithAuthorization, (me, actor(2), 1, 0, type(uint256).max, 0, 27, 0, 0)),
            abi.encodeWithSignature("balanceOf(address)", me),
            abi.encodeWithSignature("allowance(address,address)", me, me),
            abi.encodeWithSignature("authorizationState(address,bytes32)", me, 0)
        ];
        for (uint256 i; i < c.length; i++) {
            bytes memory short = c[i];
            uint256 length = short.length - 1 - cut % (short.length - 4);
            assembly {
                mstore(short, length)
            }
            vm.prank(me);
            (bool ok,) = address(deployed).call(short);
            require(!ok, "took a short call");
            vm.prank(me);
            (ok,) = address(twin).call(short);
            require(!ok, "the twin took a short call");
        }
    }

    /// Bits above an address are refused, never read as another account.
    function test_dirtyAddresses(uint256 high) public {
        high = (high % type(uint96).max + 1) << 160;
        vm.prank(actor(0));
        deployed.deposit{value: 10}();
        bytes4 t = Creance.transfer.selector;
        vm.prank(actor(0));
        (bool ok,) = address(deployed).call(abi.encodeWithSelector(t, high | uint160(actor(1)), 1));
        require(!ok);
        vm.prank(actor(0));
        (ok,) = address(deployed).call(
            abi.encodeWithSelector(Creance.tie.selector, high | uint160(actor(0)), 1, 27, uint256(1), uint256(1))
        );
        require(!ok);
    }
}
