import Blanc.Solvent
import Creance.Books
import Creance.Walk

/-!
# Walking the coin

What each small piece of `Creance/Coin.lean` does to the stack, the storage and
the claim still to be met.
-/

namespace Creance

open Blanc Jaune
open Jaune.Ninst Ninst

variable {e : Sevm} {H : Stor → B256 → Prop} {Γ : Nat → Claim}
variable {xs : List B256} {σ : Stor} {b : B256} {f g : Func}

@[simp] theorem prepend_nil' : ([] : Line) +++ f = f := rfl
@[simp] theorem prepend_cons' {i : Ninst} {l : Line} : (i :: l) +++ f = i ::: (l +++ f) := rfl
theorem prepend_append' {l m : Line} : (l ++ m) +++ f = l +++ (m +++ f) := by
  induction l with
  | nil => rfl
  | cons i l ih => show i ::: ((l ++ m) +++ f) = i ::: (l +++ (m +++ f)); rw [ih]

theorem walk_push {w : B256} :
    walk e H Γ (pushB256 w ::: f) xs σ b = walk e H Γ f (w :: xs) σ b := by
  show walk e H Γ f ((Bytes.sig w.toBytes).toB256 :: xs) σ b = _
  rw [Bytes.toB256_sig, B256.toB256_toBytes]

/-- Try to work out one plain instruction. -/
theorem walk_reg {r : Rinst} {ys : List B256} (h1 : r ≠ .sload) (h2 : r ≠ .sstore)
    (h : result e r xs = some ys) :
    walk e H Γ (Ninst.reg r ::: f) xs σ b = walk e H Γ f ys σ b := by
  show ask e H (walk e H Γ f) (.reg r) xs σ b = _
  cases r <;> first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | (unfold ask; simp -implicitDefEqProofs only [h])

theorem walk_sload {k : B256} :
    walk e H Γ (sload ::: f) (k :: xs) σ b = walk e H Γ f (σ.get k :: xs) σ b := rfl

theorem walk_sstore {k v : B256} :
    walk e H Γ (sstore ::: f) (k :: v :: xs) σ b = walk e H Γ f xs (σ.set k v) b := rfl

theorem walk_branch {x : B256} :
    walk e H Γ (f <?> g) (x :: xs) σ b =
      ((x = 0 → walk e H Γ g xs σ b) ∧ (x ≠ 0 → walk e H Γ f xs σ b)) := rfl

theorem walk_call {k : Nat} : walk e H Γ (.call k) xs σ b = Γ k xs σ b := rfl

macro "one" : tactic => `(tactic| rfl)

theorem walk_dup0 {x} : walk e H Γ (dup 0 ::: f) (x :: xs) σ b =
    walk e H Γ f (x :: x :: xs) σ b := rfl
theorem walk_dup1 {x y} : walk e H Γ (dup 1 ::: f) (x :: y :: xs) σ b =
    walk e H Γ f (y :: x :: y :: xs) σ b := rfl
theorem walk_dup2 {x y z} : walk e H Γ (dup 2 ::: f) (x :: y :: z :: xs) σ b =
    walk e H Γ f (z :: x :: y :: z :: xs) σ b := rfl
theorem walk_dup3 {x y z w} : walk e H Γ (dup 3 ::: f) (x :: y :: z :: w :: xs) σ b =
    walk e H Γ f (w :: x :: y :: z :: w :: xs) σ b := rfl
theorem walk_dup5 {x y z w u v} :
    walk e H Γ (dup 5 ::: f) (x :: y :: z :: w :: u :: v :: xs) σ b =
    walk e H Γ f (v :: x :: y :: z :: w :: u :: v :: xs) σ b := rfl
theorem walk_swap0 {x y} : walk e H Γ (swap 0 ::: f) (x :: y :: xs) σ b =
    walk e H Γ f (y :: x :: xs) σ b := rfl
theorem walk_pop {x} : walk e H Γ (pop ::: f) (x :: xs) σ b = walk e H Γ f xs σ b := rfl
theorem walk_add {x y} : walk e H Γ (add ::: f) (x :: y :: xs) σ b =
    walk e H Γ f ((x + y) :: xs) σ b := rfl
theorem walk_sub {x y} : walk e H Γ (sub ::: f) (x :: y :: xs) σ b =
    walk e H Γ f ((x - y) :: xs) σ b := rfl
theorem walk_div {x y} : walk e H Γ (div ::: f) (x :: y :: xs) σ b =
    walk e H Γ f ((x / y) :: xs) σ b := rfl
theorem walk_lt {x y} : walk e H Γ (lt ::: f) (x :: y :: xs) σ b =
    walk e H Γ f (B256.ltCheck x y :: xs) σ b := rfl
theorem walk_gt {x y} : walk e H Γ (gt ::: f) (x :: y :: xs) σ b =
    walk e H Γ f (B256.gtCheck x y :: xs) σ b := rfl
theorem walk_eq {x y} : walk e H Γ (Ninst.eq ::: f) (x :: y :: xs) σ b =
    walk e H Γ f (B256.eqCheck x y :: xs) σ b := rfl
theorem walk_iszero {x} : walk e H Γ (iszero ::: f) (x :: xs) σ b =
    walk e H Γ f (B256.eqCheck x 0 :: xs) σ b := rfl
theorem walk_and {x y} : walk e H Γ (Ninst.and ::: f) (x :: y :: xs) σ b =
    walk e H Γ f ((x &&& y) :: xs) σ b := rfl
theorem walk_or {x y} : walk e H Γ (Ninst.or ::: f) (x :: y :: xs) σ b =
    walk e H Γ f ((x ||| y) :: xs) σ b := rfl
theorem walk_not {x} : walk e H Γ (Ninst.not ::: f) (x :: xs) σ b =
    walk e H Γ f ((~~~ x) :: xs) σ b := rfl
theorem walk_shl {x y} : walk e H Γ (shl ::: f) (x :: y :: xs) σ b =
    walk e H Γ f ((y <<< x.toNat) :: xs) σ b := rfl
theorem walk_caller : walk e H Γ (caller ::: f) xs σ b =
    walk e H Γ f (e.caller.toB256 :: xs) σ b := rfl
theorem walk_callvalue : walk e H Γ (callvalue ::: f) xs σ b =
    walk e H Γ f (e.value :: xs) σ b := rfl
theorem walk_address : walk e H Γ (address ::: f) xs σ b =
    walk e H Γ f (e.currentTarget.toB256 :: xs) σ b := rfl
theorem walk_timestamp : walk e H Γ (timestamp ::: f) xs σ b =
    walk e H Γ f (e.benvStat.time :: xs) σ b := rfl
theorem walk_calldataload {x} : walk e H Γ (calldataload ::: f) (x :: xs) σ b =
    walk e H Γ f (Sevm.dataWord e x :: xs) σ b := rfl
theorem walk_mstore {x y} : walk e H Γ (mstore ::: f) (x :: y :: xs) σ b =
    walk e H Γ f xs σ b := rfl
theorem walk_calldatacopy {x y z} : walk e H Γ (calldatacopy ::: f) (x :: y :: z :: xs) σ b =
    walk e H Γ f xs σ b := rfl
theorem walk_log3 {x y z u v} :
    walk e H Γ (Ninst.reg (.log 3) ::: f) (x :: y :: z :: u :: v :: xs) σ b =
    walk e H Γ f xs σ b := rfl
theorem walk_gas : walk e H Γ (gas ::: f) xs σ b = ∀ v, walk e H Γ f (v :: xs) σ b := rfl
theorem walk_chainid : walk e H Γ (chainid ::: f) xs σ b = ∀ v, walk e H Γ f (v :: xs) σ b := rfl
theorem walk_calldatasize : walk e H Γ (calldatasize ::: f) xs σ b =
    ∀ v, walk e H Γ f (v :: xs) σ b := rfl
theorem walk_selfbalance : walk e H Γ (selfbalance ::: f) xs σ b =
    ∀ v, walk e H Γ f (v :: xs) σ b := rfl
theorem walk_mload {x} : walk e H Γ (mload ::: f) (x :: xs) σ b =
    ∀ v, walk e H Γ f (v :: xs) σ b := rfl
theorem walk_keccak {x y} : walk e H Γ (keccak256 ::: f) (x :: y :: xs) σ b =
    ∀ v, walk e H Γ f (v :: xs) σ b := rfl
theorem walk_staticcall {x1 x2 x3 x4 x5 x6} :
    walk e H Γ (staticcall ::: f) (x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: xs) σ b =
      (H σ b ∧ ∀ v b', H σ b' → walk e H Γ f (v :: xs) σ b') := rfl
theorem walk_xcall {x1 x2 v x4 x5 x6 x7} :
    walk e H Γ (Ninst.call ::: f) (x1 :: x2 :: v :: x4 :: x5 :: x6 :: x7 :: xs) σ b =
      (walk e H Γ f (0 :: xs) σ b ∧
        (v ≤ b → H σ (b - v) ∧ ∀ w σ' b', H σ' b' → walk e H Γ f (w :: xs) σ' b')) := rfl
theorem walk_return : walk e H Γ Func.return_ xs σ b = H σ b := rfl
theorem walk_revert : walk e H Γ Func.revert xs σ b = True := by
  unfold Func.revert; rw [walk_push, walk_push]; rfl

/-! ## Pieces -/

section Pieces

attribute [local simp] walk_push walk_dup0 walk_dup1 walk_dup2 walk_dup3 walk_dup5 walk_swap0
  walk_pop walk_add walk_sub walk_div walk_lt walk_gt walk_eq walk_iszero walk_and walk_or
  walk_not walk_shl walk_caller walk_callvalue walk_address walk_timestamp walk_calldataload
  walk_mstore walk_calldatacopy walk_log3 walk_gas walk_chainid walk_calldatasize
  walk_selfbalance walk_mload walk_keccak walk_return walk_sload walk_sstore

theorem step_mstoreAt {i x} : walk e H Γ (mstoreAt i +++ f) (x :: xs) σ b =
    walk e H Γ f xs σ b := by simp -implicitDefEqProofs only [mstoreAt, prepend_cons', prepend_nil', walk_push, walk_mstore]

theorem step_arg {k} : walk e H Γ (arg k +++ f) xs σ b =
    walk e H Γ f (Sevm.dataWord e (32 * k + 4) :: xs) σ b := by
  simp -implicitDefEqProofs only [arg, cdl, prepend_cons', prepend_nil', walk_push, walk_calldataload]

theorem step_argCopy {i j k} : walk e H Γ (argCopy i j k +++ f) xs σ b =
    walk e H Γ f xs σ b := by
  simp -implicitDefEqProofs only [argCopy, cdc, prepend_cons', prepend_nil', walk_push, walk_calldatacopy]

theorem step_log2 {i j x y z} : walk e H Γ (logWith 2 i j +++ f) (x :: y :: z :: xs) σ b =
    walk e H Γ f xs σ b := by
  simp -implicitDefEqProofs only [logWith, prepend_cons', prepend_nil', walk_push]
  exact walk_log3

theorem step_fact {F : Fact} {a : Adr} : walk e H Γ (factKey F +++ f) (a.toB256 :: xs) σ b =
    walk e H Γ f (at_ F a :: xs) σ b := by
  simp -implicitDefEqProofs only [factKey, prepend_cons', prepend_nil', walk_push, walk_or]; rfl

/-- The address in argument `k`. -/
def argAdr (e : Sevm) (k : B256) : Adr := (Sevm.dataWord e (32 * k + 4)).toAdr

theorem step_mask : walk e H Γ (pushAddressMask +++ f) xs σ b =
    walk e H Γ f (addressMask :: xs) σ b := by
  simp -implicitDefEqProofs only [pushAddressMask, prepend_cons', prepend_nil', walk_push, walk_not, walk_shl]
  rw [← addressMask_eq_shl]

theorem step_addressArg {k} : walk e H Γ (addressArg k +++ f) xs σ b =
    walk e H Γ f ((argAdr e k).toB256 :: xs) σ b := by
  simp -implicitDefEqProofs only [addressArg, clean, prepend_append', step_arg, step_mask, prepend_cons', prepend_nil',
    walk_not, walk_and, clean_eq]
  rfl

/-- Today, as the block's clock has it. -/
def now (e : Sevm) : B256 := e.benvStat.time / 86400

theorem step_today : walk e H Γ (today +++ f) xs σ b = walk e H Γ f (now e :: xs) σ b := by
  simp -implicitDefEqProofs only [today, prepend_cons', prepend_nil', walk_push, walk_timestamp, walk_div]; rfl

theorem step_hashKey {tag} (h : ∀ v, walk e H Γ f (hashed tag v :: xs) σ b) :
    walk e H Γ (hashKey tag +++ f) xs σ b := by
  simp -implicitDefEqProofs only [hashKey, prepend_append', pushList, List.map, prepend_cons', prepend_nil', walk_push,
    walk_keccak, walk_and, walk_or]
  exact h

theorem step_returnTrue : walk e H Γ returnTrue xs σ b = H σ b := by
  simp -implicitDefEqProofs only [returnTrue, walk_push, step_mstoreAt, pushList, List.map, prepend_cons', prepend_nil',
    walk_return]

theorem step_retWord {x} : walk e H Γ retWord (x :: xs) σ b = H σ b := by
  simp -implicitDefEqProofs only [retWord, returnMemoryRange, step_mstoreAt, pushList, List.map, walk_push,
    prepend_cons', prepend_nil', walk_return]

theorem step_badPayee {w : B256}
    (h : ∀ flag, (flag = 0 → ∃ c : Adr, w = c.toB256 ∧ c ≠ 0) → walk e H Γ f (flag :: w :: xs) σ b) :
    walk e H Γ (badPayee +++ f) (w :: xs) σ b := by
  simp -implicitDefEqProofs only [badPayee, checkNonAddress, prepend_append', prepend_cons', prepend_nil', step_mask,
    walk_dup0, walk_dup1, walk_and, walk_iszero, walk_or, walk_address, walk_eq]
  apply h
  intro h0
  obtain ⟨_, h1⟩ := or_eq_zero.mp h0
  obtain ⟨h2, h3⟩ := or_eq_zero.mp h1
  obtain ⟨c, hc⟩ := validAdr_iff.mpr h3
  refine ⟨c, hc.symm, ?_⟩
  rintro rfl
  exact eqCheck_zero.mp h2 (hc.symm.trans (toB256_eq_zero.mpr rfl))

theorem step_domain (h : ∀ v, walk e H Γ f (v :: xs) σ b) :
    walk e H Γ (domain +++ f) xs σ b := by
  simp -implicitDefEqProofs only [domain, prepend_append', prepend_cons', prepend_nil', pushList, List.map, walk_push,
    step_mstoreAt, walk_chainid, walk_address, walk_keccak]
  intro _ v; exact h v

theorem step_signer {k m} (h0 : H σ b)
    (h : ∀ v b', H σ b' → walk e H Γ f (v :: xs) σ b') :
    walk e H Γ (signer k +++ f) (m :: xs) σ b := by
  simp -implicitDefEqProofs only [signer, prepend_append']
  apply step_domain
  intro d
  simp -implicitDefEqProofs only [prepend_cons', prepend_nil', pushList, List.map, walk_push, walk_swap0, walk_mstore,
    step_mstoreAt, walk_keccak, step_arg, walk_gas, walk_staticcall, walk_pop, walk_mload]
  exact fun _ _ => ⟨h0, fun _ b' hb v => h v b' hb⟩

theorem step_wrongSigner {s} (h : ∀ flag, walk e H Γ f (flag :: xs) σ b) :
    walk e H Γ (wrongSigner +++ f) (s :: xs) σ b := by
  simp -implicitDefEqProofs only [wrongSigner, prepend_append', prepend_cons', prepend_nil', walk_dup0, walk_iszero,
    walk_swap0, step_arg, walk_eq, walk_or]
  exact h _

theorem step_notMine
    (h : ∀ flag, (flag = 0 → σ.get (at_ .keeper (argAdr e 0)) = e.caller.toB256 ∧
        σ.get (at_ .keeper (argAdr e 0)) ≠ 0) →
      walk e H Γ f (flag :: (argAdr e 0).toB256 :: xs) σ b) :
    walk e H Γ (notMine +++ f) xs σ b := by
  simp -implicitDefEqProofs only [notMine, prepend_append', prepend_cons', prepend_nil', step_addressArg, walk_dup0,
    step_fact, walk_sload, walk_iszero, walk_swap0, walk_caller, walk_eq, walk_or]
  apply h
  intro h0
  obtain ⟨h1, h2⟩ := or_eq_zero.mp h0
  refine ⟨?_, eqCheck_zero.mp h2⟩
  have h3 := eqCheck_zero.not.mp (by simpa using eqCheck_zero.mp h1)
  exact (not_not.mp h3).symm

/-- The storage after the keeper sets a line. -/
def afterSet (σ : Stor) (a : Adr) (limit today : B256) : Stor :=
  let σ := ((σ.set (at_ .limit a) limit).set (at_ .day a) today).set (at_ .spent a) 0
  let n := σ.get (at_ .turn a)
  σ.set (at_ .turn a) (B256.eqCheck (B256.eqCheck (~~~ n) 0) 0 + n)

theorem step_setLine {l : B256} {a : Adr} :
    walk e H Γ (setLine +++ f) (l :: a.toB256 :: xs) σ b =
      walk e H Γ f (a.toB256 :: xs) (afterSet σ a l (now e)) b := by
  simp -implicitDefEqProofs only [setLine, prepend_append', prepend_cons', prepend_nil', walk_dup0, walk_dup1,
    step_mstoreAt, step_fact, walk_sstore, step_today, walk_push, walk_sload, walk_not,
    walk_iszero, walk_add, walk_swap0, walk_caller, step_log2, afterSet, now]

end Pieces

end Creance
