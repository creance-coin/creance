import Blanc.RevertPayload
import Blanc.CommonCore

/-!
# The coin

One coin is a claim on ether held by the contract. Anyone can turn ether into
coins and coins back into ether. An account may be put on a line: a keeper
sets the most it can pay out in a day, and can call everything back.

Every function that pays coins out of an account ends in `gate`, and `gate`
ends in `settle`. No other code lowers a balance.
-/

namespace Creance

open Blanc Jaune
open Jaune.Ninst Ninst

/-! ## Words -/

def coinName : String := "Creance"
def coinSymbol : String := "CREA"
def coinVersion : String := "1"

def domainTypehash : B256 := Blanc.String.keccak
  "EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"
def nameHash : B256 := Blanc.String.keccak coinName
def versionHash : B256 := Blanc.String.keccak coinVersion
/-- The signed payment of EIP-3009. -/
def payTypehash : B256 := Blanc.String.keccak
  "TransferWithAuthorization(address from,address to,uint256 value,uint256 validAfter,uint256 validBefore,bytes32 nonce)"
/-- An agent's consent to go on a keeper's line. -/
def tieTypehash : B256 := Blanc.String.keccak "Tie(address agent,address keeper)"

def usedEvent : B256 := signatureHash "AuthorizationUsed" [.address, .bytes 32]
def lineEvent : B256 := signatureHash "LineSet" [.address, .address, .uint256]

/-! ## Where things are stored

A balance lives at the account's own address. The five facts about a line live
at the address with a small tag above it. Allowances and used payments are
hashed, with the top bit or the next one set. No two of these can meet. -/

inductive Fact
  | keeper | limit | day | spent | turn
deriving DecidableEq

def Fact.tag : Fact → UInt64
  | .keeper => 0x100000000
  | .limit => 0x200000000
  | .day => 0x300000000
  | .spent => 0x400000000
  | .turn => 0x500000000

def Fact.word (f : Fact) : B256 := ⟨⟨0, f.tag⟩, 0⟩

/-- `(address -- key)` -/
def factKey (f : Fact) : Line := [pushB256 f.word, Ninst.or]

def usedTag : B256 := ⟨⟨0x4000000000000000, 0⟩, 0⟩
def allowanceTag : B256 := ⟨⟨0x8000000000000000, 0⟩, 0⟩
def low254 : B256 := ⟨⟨0x3fffffffffffffff, 0xffffffffffffffff⟩, ⟨0xffffffffffffffff, 0xffffffffffffffff⟩⟩

/-- `( -- key)`, hashing memory words 0 and 1. -/
def hashKey (tag : B256) : Line :=
  pushList [64, 0] ++ [keccak256, pushB256 low254, Ninst.and, pushB256 tag, Ninst.or]

/-! ## Small pieces -/

def retWord : Func := mstoreAt 0 +++ returnMemoryRange 0 32

/-- Clear everything above an address. -/
def clean : Line := pushAddressMask ++ [Ninst.not, Ninst.and]
def addressArg (k : B256) : Line := arg k ++ clean

/-- `(to -- bad? :: to)`: not an address, or nobody, or this contract. -/
def badPayee : Line :=
  [dup 0] ++ checkNonAddress ++ [dup 1, iszero, Ninst.or, dup 1, address, Ninst.eq, Ninst.or]

/-- `( -- today)`: whole days since 1970, UTC. -/
def today : Line := [pushB256 86400, timestamp, div]

/-- `(from :: to -- from :: to)` with the amount in memory word 0. -/
def logPaid : Line := [dup 1, dup 1, pushB256 transferEvent] ++ logWith 2 0 1

/-! ## Shared code, by table index -/

def fallbackAt : Nat := 1
def gateAt : Nat := 2
def spendAt : Nat := 3
def settleAt : Nat := 4
def lowBalanceAt : Nat := 5
def overLineAt : Nat := 6
def badPayeeAt : Nat := 7
def notKeeperAt : Nat := 8
def badSignatureAt : Nat := 9
def staleAt : Nat := 10
def usedAt : Nat := 11
def lowAllowanceAt : Nat := 12
def tiedAt : Nat := 13
def sendFailedAt : Nat := 14

/-- `(amount :: from :: to)`. Pays `amount` out of `from`. If `to` is zero the
coins go back into ether and the ether goes to `from`. -/
def settle : Func :=
  dup 1 ::: sload ::: dup 1 ::: dup 1 ::: lt :::
  (.call lowBalanceAt) <?>
  (dup 1 ::: swap 0 ::: sub ::: dup 2 ::: sstore :::
   dup 2 ::: iszero :::
   (dup 0 ::: mstoreAt 0 +++ swap 0 ::: 
      -- from :: amount :: 0
      pushB256 0 ::: dup 1 ::: pushB256 transferEvent ::: logWith 2 0 1 +++
      pushList [0, 0, 0, 0] +++ dup 5 ::: dup 5 ::: gas ::: call :::
      iszero ::: (.call sendFailedAt) <?> returnTrue) <?>
   (dup 0 ::: dup 3 ::: sload ::: add ::: dup 3 ::: sstore :::
      mstoreAt 0 +++ pushB256 transferEvent ::: logWith 2 0 1 +++ returnTrue))

/-- `(spent :: amount :: from :: to)`. Refuses to go over the line. -/
def spend : Func :=
  dup 2 ::: factKey .limit +++ sload ::: dup 1 ::: swap 0 ::: sub :::
  dup 2 ::: gt :::
  (.call overLineAt) <?>
  (dup 1 ::: add ::: dup 2 ::: factKey .spent +++ sstore ::: .call settleAt)

/-- `(amount :: from :: to)`. An account with no keeper goes straight through. -/
def gate : Func :=
  dup 1 ::: factKey .keeper +++ sload ::: iszero :::
  (.call settleAt) <?>
  (today +++ dup 2 ::: factKey .day +++ dup 0 ::: sload :::
   -- day :: dayKey :: today :: amount :: from :: to
   dup 2 ::: gt :::
   (sstore ::: pushB256 0 ::: .call spendAt) <?>
   (pop ::: pop ::: dup 1 ::: factKey .spent +++ sload ::: .call spendAt))

/-! ## The line -/

/-- `(limit :: agent -- agent)`. Sets the line and starts its day again. -/
def setLine : Line :=
  [dup 0] ++ mstoreAt 0 ++
  [dup 1] ++ factKey .limit ++ [sstore] ++
  today ++ [dup 1] ++ factKey .day ++ [sstore] ++
  [pushB256 0, dup 1] ++ factKey .spent ++ [sstore] ++
  [dup 0] ++ factKey .turn ++ [dup 0, sload, dup 0, Ninst.not, iszero, iszero, add, swap 0, sstore] ++
  [caller, dup 1, pushB256 lineEvent] ++ logWith 2 0 1

/-- `( -- not mine? :: agent)`, for the agent in argument 0. An account with no
keeper is nobody's, even for a call that claims to come from address 0. -/
def notMine : Line :=
  addressArg 0 ++ [dup 0] ++ factKey .keeper ++
  [sload, dup 0, iszero, swap 0, caller, Ninst.eq, iszero, Ninst.or]

/-- `line(agent, perDay)`: the keeper sets the most the agent can pay out in a day. -/
def line : Func :=
  notMine +++ (.call notKeeperAt) <?> (arg 1 +++ setLine +++ returnTrue)

/-- `recall(agent)`: the keeper sets the line to zero and takes everything back. -/
def recall : Func :=
  notMine +++ (.call notKeeperAt) <?>
  (pushB256 0 ::: setLine +++ caller ::: swap 0 ::: dup 0 ::: sload ::: .call settleAt)

/-! ## Signatures -/

/-- `( -- domain)`, using memory words 0 to 4. -/
def domain : Line :=
  [pushB256 domainTypehash] ++ mstoreAt 0 ++ [pushB256 nameHash] ++ mstoreAt 1 ++
  [pushB256 versionHash] ++ mstoreAt 2 ++ [chainid] ++ mstoreAt 3 ++
  [address] ++ mstoreAt 4 ++ pushList [160, 0] ++ [keccak256]

/-- `(message hash -- signer)`, with v, r, s in arguments `k`, `k+1`, `k+2`.
The signer is zero when the signature is not valid. -/
def signer (k : B256) : Line :=
  domain ++
  -- domain :: message
  [swap 0, pushB256 34, mstore, pushB256 (⟨⟨0x1901000000000000, 0⟩, 0⟩ : B256)] ++ mstoreAt 0 ++
  [pushB256 2, mstore] ++ pushList [66, 0] ++ [keccak256] ++
  mstoreAt 0 ++ arg k ++ mstoreAt 1 ++ arg (k + 1) ++ mstoreAt 2 ++ arg (k + 2) ++ mstoreAt 3 ++
  [pushB256 0] ++ mstoreAt 4 ++
  pushList [32, 128, 128, 0, 1] ++ [gas, staticcall, pop, pushB256 128, mload]

/-- `(signer -- wrong?)`: nobody signed, or somebody other than argument 0. -/
def wrongSigner : Line := [dup 0, iszero, swap 0] ++ arg 0 ++ [Ninst.eq, iszero, Ninst.or]

/-- `tie(agent, perDay, v, r, s)`: put an agent on the caller's line, with the
agent's signature. An agent has one keeper for good. -/
def tie : Func :=
  addressArg 0 +++ factKey .keeper +++ sload :::
  (.call tiedAt) <?>
  (pushB256 tieTypehash ::: mstoreAt 0 +++ arg 0 +++ mstoreAt 1 +++ caller ::: mstoreAt 2 +++
   pushList [96, 0] +++ keccak256 ::: signer 2 +++ wrongSigner +++
   (.call badSignatureAt) <?>
   (caller ::: addressArg 0 +++ factKey .keeper +++ sstore :::
    addressArg 0 +++ arg 1 +++ setLine +++ returnTrue))

/-- `transferWithAuthorization(from, to, value, validAfter, validBefore, nonce, v, r, s)` -/
def payWithSignature : Func :=
  arg 3 +++ timestamp ::: gt ::: iszero :::
  (.call staleAt) <?>
  (arg 4 +++ timestamp ::: lt ::: iszero :::
   (.call staleAt) <?>
   (arg 1 +++ badPayee +++
    (.call badPayeeAt) <?>
    (argCopy 0 0 1 +++ argCopy 1 5 1 +++ hashKey usedTag +++ dup 0 ::: sload :::
     (.call usedAt) <?>
     (pushB256 1 ::: swap 0 ::: sstore :::
      pushB256 payTypehash ::: mstoreAt 0 +++ argCopy 1 0 6 +++
      pushList [224, 0] +++ keccak256 ::: signer 6 +++ wrongSigner +++
      (.call badSignatureAt) <?>
      (arg 5 +++ arg 0 +++ pushB256 usedEvent ::: logWith 2 0 0 +++
       addressArg 0 +++ arg 2 +++ .call gateAt)))))

/-! ## Ether in and out -/

/-- `(account)`. Credits the ether that came with the call. -/
def credit : Func :=
  dup 0 ::: sload ::: callvalue ::: add ::: dup 1 ::: sstore :::
  callvalue ::: mstoreAt 0 +++
  pushB256 0 ::: pushB256 transferEvent ::: logWith 2 0 1 +++ returnTrue

def deposit : Func := caller ::: credit
def depositTo : Func := arg 0 +++ badPayee +++ (.call badPayeeAt) <?> credit

/-- Plain ether is a deposit. A call to a function that isn't here fails. -/
def fallback : Func := calldatasize ::: iszero ::: deposit <?> Func.revert

def withdraw : Func := pushB256 0 ::: caller ::: arg 0 +++ .call gateAt

/-! ## The ERC-20 part -/

def transfer : Func :=
  arg 0 +++ badPayee +++ (.call badPayeeAt) <?> (caller ::: arg 1 +++ .call gateAt)

/-- `( -- key)` for the owner in argument 0 and the caller. -/
def approve : Func :=
  caller ::: mstoreAt 0 +++ addressArg 0 +++ mstoreAt 1 +++
  arg 1 +++ hashKey allowanceTag +++ sstore :::
  argCopy 0 1 1 +++ addressArg 0 +++ caller ::: pushB256 approvalEvent ::: logWith 2 0 1 +++
  returnTrue

def transferFrom : Func :=
  arg 1 +++ badPayee +++
  (.call badPayeeAt) <?>
  (addressArg 0 +++ arg 2 +++
   -- amount :: from :: to
   dup 1 ::: caller ::: Ninst.eq :::
   (.call gateAt) <?>
   (dup 1 ::: mstoreAt 0 +++ caller ::: mstoreAt 1 +++ hashKey allowanceTag +++ dup 0 ::: sload :::
    -- allowed :: key :: amount :: from :: to
    dup 0 ::: isMax +++
    (pop ::: pop ::: .call gateAt) <?>
    (dup 2 ::: dup 1 ::: lt :::
     (.call lowAllowanceAt) <?>
     (dup 2 ::: swap 0 ::: sub ::: swap 0 ::: sstore ::: .call gateAt))))

/-! ## Reading -/

def text (s : String) : Func :=
  pushB256 (Blanc.String.toBytes s).toB256 :::
  pushB256 (Nat.toB256 (256 - 8 * (Blanc.String.toBytes s).length)) ::: shl :::
  pushList [Nat.toB256 (Blanc.String.toBytes s).length, 32] +++
  mstoreAt 0 +++ mstoreAt 1 +++ mstoreAt 2 +++ returnMemoryRange 0 96

def name : Func := text coinName
def symbol : Func := text coinSymbol
def version : Func := text coinVersion
def decimals : Func := pushB256 13 ::: retWord
def totalSupply : Func := selfbalance ::: retWord
def balanceOf : Func := addressArg 0 +++ sload ::: retWord
def allowance : Func :=
  addressArg 0 +++ mstoreAt 0 +++ addressArg 1 +++ mstoreAt 1 +++
  hashKey allowanceTag +++ sload ::: retWord
def authorizationState : Func := argCopy 0 0 2 +++ hashKey usedTag +++ sload ::: retWord
def domainSeparator : Func := domain +++ retWord

/-- `lineOf(agent)`: keeper, limit, day last used, spent that day, and how many
times the keeper has acted. -/
def lineOf : Func :=
  addressArg 0 +++
  dup 0 ::: factKey .keeper +++ sload ::: mstoreAt 0 +++
  dup 0 ::: factKey .limit +++ sload ::: mstoreAt 1 +++
  dup 0 ::: factKey .day +++ sload ::: mstoreAt 2 +++
  dup 0 ::: factKey .spent +++ sload ::: mstoreAt 3 +++
  factKey .turn +++ sload ::: mstoreAt 4 +++ returnMemoryRange 0 160

/-! ## The program -/

/-- Runs `f` only if the call carries all of its `n` arguments. A wallet that
drops a byte would otherwise move a different amount. -/
def whole (n : Nat) (f : Func) : Func :=
  pushB256 (Nat.toB256 (4 + 32 * n)) ::: calldatasize ::: lt ::: (Func.revert <?> f)

def entries : List (B256 × Func) :=
  [ (selector "name" [], nonpayable name),
    (selector "approve" [.address, .uint256], nonpayable (whole 2 approve)),
    (selector "totalSupply" [], nonpayable totalSupply),
    (selector "transferFrom" [.address, .address, .uint256], nonpayable (whole 3 transferFrom)),
    (selector "withdraw" [.uint256], nonpayable (whole 1 withdraw)),
    (selector "decimals" [], nonpayable decimals),
    (selector "DOMAIN_SEPARATOR" [], nonpayable domainSeparator),
    (selector "version" [], nonpayable version),
    (selector "balanceOf" [.address], nonpayable (whole 1 balanceOf)),
    (selector "lineOf" [.address], nonpayable (whole 1 lineOf)),
    (selector "symbol" [], nonpayable symbol),
    (selector "transfer" [.address, .uint256], nonpayable (whole 2 transfer)),
    (selector "depositTo" [.address], whole 1 depositTo),
    (selector "tie" [.address, .uint256, .uint 8, .bytes 32, .bytes 32], nonpayable (whole 5 tie)),
    (selector "line" [.address, .uint256], nonpayable (whole 2 line)),
    (selector "recall" [.address], nonpayable (whole 1 recall)),
    (selector "deposit" [], deposit),
    (selector "allowance" [.address, .address], nonpayable (whole 2 allowance)),
    (selector "transferWithAuthorization"
      [.address, .address, .uint256, .uint256, .uint256, .bytes 32, .uint 8, .bytes 32, .bytes 32],
      nonpayable (whole 9 payWithSignature)),
    (selector "authorizationState" [.address, .bytes 32], nonpayable (whole 2 authorizationState)) ]

/-- Ends a call with a short reason. -/
def no (why : String) : Func := .revertWith why

def coin : Prog :=
  { main := Func.mainWith fallbackAt (DispatchTree.ofSorted entries)
    aux :=
      [ fallback, gate, spend, settle,
        no "balance too low", no "over the line", no "bad payee", no "not your line",
        no "bad signature", no "too early or too late", no "already used",
        no "allowance too low", no "already on a line", no "ether not taken" ] }

end Creance
