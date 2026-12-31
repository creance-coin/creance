// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

import {Dollar, Purse, Purses} from "../src/Purse.sol";

interface Vm {
    function addr(uint256) external pure returns (address);
    function sign(uint256, bytes32) external pure returns (uint8, bytes32, bytes32);
    function prank(address) external;
    function warp(uint256) external;
    function store(address, bytes32, bytes32) external;
    function skip(bool) external;
}

interface USDC is Dollar {
    function transferWithAuthorization(address, address, uint256, uint256, uint256, bytes32, bytes memory) external;
    function permit(address, address, uint256, uint256, bytes memory) external;
    function cancelAuthorization(address, bytes32, bytes memory) external;
    function nonces(address) external view returns (uint256);
}

/// Runs against Circle's own USDC, on a fork of the Base Sepolia test network.
contract PurseTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    USDC constant usdc = USDC(0x036CbD53842c5426634e7929541eC2318f3dCF7e);
    bytes32 constant PAY = keccak256(
        "TransferWithAuthorization(address from,address to,uint256 value,uint256 validAfter,uint256 validBefore,bytes32 nonce)"
    );

    uint256 constant AGENT = 0xA6E27;
    address keeper = vm.addr(0xCEE9E12);
    address shop = vm.addr(0x5409);
    Purse purse;
    uint256 day;

    function setUp() public {
        if (address(usdc).code.length == 0) vm.skip(true);
        Purses purses = new Purses();
        vm.prank(keeper);
        purse = purses.open(usdc, vm.addr(AGENT), 3, 100_000, 0);
        fund(address(purse), 50_000_000);
        day = block.timestamp / 1 days;
    }

    /// Balances live in the low bits of slot 9's mapping.
    function fund(address who, uint256 amount) internal {
        vm.store(address(usdc), keccak256(abi.encode(who, 9)), bytes32(amount));
        require(usdc.balanceOf(who) == amount, "funding");
    }

    function signed(uint256 k, address to, uint256 value, uint256 before, bytes32 nonce)
        internal
        view
        returns (bytes memory)
    {
        bytes32 m = keccak256(abi.encode(PAY, address(purse), to, value, 0, before, nonce));
        (uint8 v, bytes32 r, bytes32 s) =
            vm.sign(k, keccak256(abi.encodePacked("\x19\x01", usdc.DOMAIN_SEPARATOR(), m)));
        return abi.encode(Purse.Payment(to, value, 0, before, nonce, v, r, s));
    }

    function pay(uint256 k, uint256 value, bytes32 nonce) internal returns (bool ok) {
        uint256 before = type(uint256).max;
        bytes memory sig = signed(k, shop, value, before, nonce);
        (ok,) = address(usdc).call(
            abi.encodeCall(
                USDC.transferWithAuthorization, (address(purse), shop, value, 0, before, nonce, sig)
            )
        );
    }

    function test_pays() public {
        require(pay(AGENT, 100_000, purse.nonceOf(day, 0)));
        require(usdc.balanceOf(shop) == 100_000 && usdc.balanceOf(address(purse)) == 49_900_000);
    }

    function test_oneNumberOnePayment() public {
        require(pay(AGENT, 1, purse.nonceOf(day, 0)));
        require(!pay(AGENT, 1, purse.nonceOf(day, 0)));
        require(!pay(AGENT, 2, purse.nonceOf(day, 0)));
    }

    function test_newDay() public {
        require(pay(AGENT, 1, purse.nonceOf(day, 0)));
        require(!pay(AGENT, 1, purse.nonceOf(day + 1, 0)), "tomorrow's number");
        vm.warp((day + 1) * 1 days);
        require(!pay(AGENT, 1, purse.nonceOf(day, 1)), "yesterday's number");
        require(pay(AGENT, 1, purse.nonceOf(day + 1, 0)));
    }

    function test_recall() public {
        vm.prank(keeper);
        purse.recall(usdc);
        require(usdc.balanceOf(keeper) == 50_000_000 && usdc.balanceOf(address(purse)) == 0);
        fund(address(purse), 5_000_000);
        require(!pay(AGENT, 1, purse.nonceOf(day, 0)), "a cut line stays cut");
    }

    /// Two keepers asking for the same thing get their own purses, whatever the order.
    function test_ownAddress() public {
        Purses purses = new Purses();
        address other = vm.addr(0x07E12);
        vm.prank(keeper);
        address first = address(purses.open(usdc, shop, 1, 1, 0));
        vm.prank(other);
        require(address(purses.open(usdc, shop, 1, 1, 0)) != first);
        vm.prank(keeper);
        (bool ok,) = address(purses).call(abi.encodeCall(Purses.open, (usdc, shop, 1, 1, 0)));
        require(!ok, "the same purse twice");
        vm.prank(keeper);
        Purse second = purses.open(usdc, shop, 1, 1, bytes32(uint256(1)));
        require(address(second) != first);
        Purse[] memory mine = purses.pursesOf(keeper);
        require(mine.length == 2 && address(mine[0]) == first && mine[1] == second, "list");
        require(purses.pursesOf(other).length == 1, "other's list");
    }

    function test_onlyKeeper() public {
        (bool ok,) = address(purse).call(abi.encodeCall(Purse.line, (9, 9)));
        require(!ok);
        (ok,) = address(purse).call(abi.encodeCall(Purse.recall, (usdc)));
        require(!ok);
        vm.prank(keeper);
        purse.line(9, 9);
        require(purse.payments() == 9 && purse.most() == 9);
    }

    /// The agent's key can't be used for anything but a payment on the line.
    function test_nothingElse() public {
        bytes32 ds = usdc.DOMAIN_SEPARATOR();
        bytes32 permit = keccak256(
            abi.encode(
                keccak256("Permit(address owner,address spender,uint256 value,uint256 nonce,uint256 deadline)"),
                address(purse),
                shop,
                uint256(50_000_000),
                usdc.nonces(address(purse)),
                type(uint256).max
            )
        );
        bytes32 hash = keccak256(abi.encodePacked("\x19\x01", ds, permit));
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(AGENT, hash);
        bytes memory sig = abi.encode(Purse.Payment(shop, 1, 0, type(uint256).max, purse.nonceOf(day, 0), v, r, s));
        (bool ok,) = address(usdc).call(
            abi.encodeCall(USDC.permit, (address(purse), shop, 50_000_000, type(uint256).max, sig))
        );
        require(!ok, "permit");
        (ok,) = address(usdc).call(
            abi.encodeCall(
                USDC.permit, (address(purse), shop, 50_000_000, type(uint256).max, abi.encodePacked(r, s, v))
            )
        );
        require(!ok, "plain permit");
    }

    /// Whatever the agent signs, a day costs no more than its payments times the most each can be.
    function testFuzz_day(uint256[12] calldata values, uint8[12] calldata numbers, uint8[12] calldata days_) public {
        uint256 left = usdc.balanceOf(address(purse));
        uint256 today = day;
        for (uint256 i; i < 12; i++) {
            uint256 value = values[i] % 150_000;
            uint256 n = numbers[i] % 5;
            uint256 d = today + days_[i] % 3 - 1;
            bool ok = pay(i % 4 == 3 ? AGENT + 1 : AGENT, value, purse.nonceOf(d, n));
            if (ok) require(value <= 100_000 && n < 3 && d == today && i % 4 != 3, "over the line");
            if (i == 5) {
                require(left - usdc.balanceOf(address(purse)) <= 300_000, "first day");
                left = usdc.balanceOf(address(purse));
                today += 1;
                vm.warp(today * 1 days);
            }
        }
        require(left - usdc.balanceOf(address(purse)) <= 300_000, "second day");
    }
}
