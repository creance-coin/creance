import Creance.Steps

/-!
# The coin keeps to the rules

Every function of the deployed code, from any caller, at any depth, leaves the
coin fully backed and moves the book only by the steps in `Creance/Rules.lean`.
-/

namespace Creance

open Blanc Jaune
open Jaune.Ninst Ninst

/-- `β` can be reached from `β₀` by the rules. -/
def Since (β₀ β : Book) : Prop := ∃ acts, History β₀ acts β

theorem Since.refl {β : Book} : Since β β := ⟨[], .start⟩
theorem Since.step {β₀ β β' : Book} {act : Act} (h : Since β₀ β) (s : Step β act β') :
    Since β₀ β' := h.elim fun acts hh => ⟨acts ++ [act], .next hh s⟩

/-- What holds between any two calls: there is an ether in the contract for
every coin, and the book has only moved by the rules. -/
def coinSpec (β₀ : Book) : ContractSpec where
  prog := coin
  Inv σ v b := Stor.Solvent σ v b ∧ Since β₀ (book σ)
  Side := SumNof
  inv_forget h := ⟨wethSpec.inv_forget h.1, h.2⟩
  inv_mono h hle := ⟨wethSpec.inv_mono h.1 hle, h.2⟩
  inv_recv h he := ⟨wethSpec.inv_recv h.1 he, h.2⟩
  side_le := wethSpec.side_le
  side_transfer := wethSpec.side_transfer
  side_addBal := wethSpec.side_addBal
  inv_transfer := by
    intro st st' caller callee ca wad v h_sub h_ne h_side h_inv
    refine ⟨wethSpec.inv_transfer h_sub h_ne h_side h_inv.1, ?_⟩
    rw [show (st'.addBal callee wad).getStor ca = st.getStor ca from
      (of_state_transfer_fields (callee := callee) h_sub).1 ca]
    exact h_inv.2
  inv_recv_transfer := by
    intro st st' caller ca wad h_sub h_ne h_side h_inv
    refine ⟨wethSpec.inv_recv_transfer h_sub h_ne h_side h_inv.1, ?_⟩
    rw [show (st'.addBal ca wad).getStor ca = st.getStor ca from
      (of_state_transfer_fields (callee := ca) h_sub).1 ca]
    exact h_inv.2
  inv_addBal := by
    intro w ca a val v h_bound h_side h_inv
    refine ⟨wethSpec.inv_addBal h_bound h_side h_inv.1, ?_⟩
    rw [show (w.addBal a val).getStor ca = w.getStor ca from by
      show ((w.setBal a _).get ca).stor = (w.get ca).stor
      rw [State.setBal_get_stor]]
    exact h_inv.2

/-- In order, with nothing in flight. -/
def Held (β₀ : Book) (σ : Stor) (b : B256) : Prop := (coinSpec β₀).Inv σ 0 b

variable {β₀ : Book} {σ : Stor} {b : B256}

theorem held_hashed {tag h : B256} (ht : Tagged tag) (v : B256) (hh : Held β₀ σ b) :
    Held β₀ (σ.set (hashed tag h) v) b := by
  refine ⟨?_, by rw [book_hashed σ ht v]; exact hh.2⟩
  have := hh.1
  unfold Stor.Solvent at this ⊢
  rwa [sum_other σ (hashed_ne_adr ht) v]

/-- `x` coins leave `a`, and reach `c` unless `c` is nobody. -/
def Book.move (β : Book) (a c : Adr) (x : ℕ) : Book :=
  if c = 0 then β.take a x else (β.take a x).give c x

/-! ## What the shared code needs -/

/-- Paying is safe if the book it leads to is one the rules allow. -/
def SettleOk (β₀ : Book) (xs : List B256) (σ : Stor) (b : B256) : Prop :=
  ∃ (a c : Adr) (x : B256) (ys : List B256), xs = x :: a.toB256 :: c.toB256 :: ys ∧
    Stor.Solvent σ 0 b ∧
    (x.toNat ≤ (book σ).coins a → Since β₀ ((book σ).move a c x.toNat))

def SpendOk (β₀ : Book) (xs : List B256) (σ : Stor) (b : B256) : Prop :=
  ∃ (a c : Adr) (s x : B256) (ys : List B256), xs = s :: x :: a.toB256 :: c.toB256 :: ys ∧
    Stor.Solvent σ 0 b ∧ s.toNat ≤ (book σ).limit a ∧
    (s.toNat + x.toNat ≤ (book σ).limit a → x.toNat ≤ (book σ).coins a →
      Since β₀ (Book.move { book σ with
        spent := Function.update (book σ).spent a (s.toNat + x.toNat) } a c x.toNat))

def GateOk (β₀ : Book) (xs : List B256) (σ : Stor) (b : B256) : Prop :=
  ∃ (a c : Adr) (x : B256) (ys : List B256), xs = x :: a.toB256 :: c.toB256 :: ys ∧ Held β₀ σ b

/-- What each piece of shared code may assume. The rest only refuse. -/
def shared (β₀ : Book) : Nat → Claim
  | 0 => fun _ _ _ => False
  | 1 => fun _ _ _ => False
  | 2 => GateOk β₀
  | 3 => SpendOk β₀
  | 4 => SettleOk β₀
  | _ => fun _ _ _ => True

variable {e : Sevm} {xs : List B256}

abbrev Walk (β₀ : Book) (e : Sevm) (f : Func) (xs : List B256) (σ : Stor) (b : B256) : Prop :=
  walk e (Held β₀) (shared β₀) f xs σ b

theorem no_ok {k : Nat} (hk : 5 ≤ k) : shared β₀ k xs σ b := by
  match k, hk with
  | k + 5, _ => trivial

theorem settle_ok (h : SettleOk β₀ xs σ b) : Walk β₀ e settle xs σ b := by
  obtain ⟨a, c, x, ys, rfl, hsol, hbook⟩ := h
  unfold Walk settle
  simp -implicitDefEqProofs only [walk_dup1, walk_sload, walk_lt, walk_branch, walk_call]
  refine ⟨fun hlow => ?_, fun _ => no_ok (by decide)⟩
  have hle : x ≤ σ.get a.toB256 := not_lt.mp (ltCheck_zero.mp hlow)
  have hle' : x.toNat ≤ (book σ).coins a := B256.toNat_le_toNat hle
  have hsince := hbook hle'
  have hsum := sum_take σ a hle
  have hbk : book (σ.set a.toB256 (σ.get a.toB256 - x)) = (book σ).take a x.toNat := by
    rw [book_coin, B256.toNat_sub_eq_of_le _ _ hle]; rfl
  unfold Stor.Solvent at hsol
  rw [B256.toNat_zero] at hsol
  simp -implicitDefEqProofs only [walk_dup1, walk_swap0, walk_sub, walk_dup2, walk_sstore, walk_iszero, walk_branch]
  constructor
  · -- to somebody
    intro hc
    have hc0 : c ≠ 0 := fun h0 => eqCheck_zero.mp hc (toB256_eq_zero.mpr h0)
    simp -implicitDefEqProofs only [walk_dup0, walk_dup3, walk_sload, walk_add, walk_sstore, step_mstoreAt, walk_push,
      step_log2, step_returnTrue]
    generalize hσ₁ : σ.set a.toB256 (σ.get a.toB256 - x) = σ₁ at *
    have hnof : (σ₁.get c.toB256).toNat + x.toNat < 2 ^ 256 := by
      have h1 := coin_le_sum σ₁ c
      have h2 := B256.toNat_lt b
      omega
    have hgive : balSum (σ₁.set c.toB256 (σ₁.get c.toB256 + x)) ≤ balSum σ₁ + x.toNat := by
      rw [B256.add_comm]; exact sum_give σ₁ c x
    refine ⟨?_, ?_⟩
    · show balSum _ + (0 : B256).toNat ≤ b.toNat
      rw [B256.toNat_zero]; omega
    · show Since β₀ (book _)
      rw [book_coin, B256.toNat_add_eq_of_nof _ _ hnof]
      have hcoin : (σ₁.get c.toB256).toNat = ((book σ).take a x.toNat).coins c := by
        rw [← hbk]; rfl
      rw [hcoin, hbk]
      unfold Book.move at hsince
      rw [ite_eq_right hc0] at hsince
      exact hsince
  · -- back into ether
    intro hc
    have hc0 : c = 0 := by
      by_contra h0
      exact hc (eqCheck_zero.mpr fun h => h0 (toB256_eq_zero.mp h))
    have hs1 : Since β₀ (book (σ.set a.toB256 (σ.get a.toB256 - x))) := by
      rw [hbk]
      unfold Book.move at hsince
      rwa [ite_eq_left hc0] at hsince
    simp -implicitDefEqProofs only [walk_dup0, step_mstoreAt, walk_swap0, walk_push, walk_dup1, step_log2, pushList,
      List.map, prepend_cons', prepend_nil', walk_dup5, walk_gas, walk_xcall, walk_iszero,
      walk_branch, walk_call, step_returnTrue]
    intro _
    refine ⟨⟨fun h => ?_, fun _ => no_ok (by decide)⟩, fun hb => ⟨⟨?_, hs1⟩, ?_⟩⟩
    · exact absurd rfl (eqCheck_zero.mp h)
    · show balSum _ + (0 : B256).toNat ≤ (b - x).toNat
      rw [B256.toNat_zero, B256.toNat_sub_eq_of_le _ _ hb]
      have := B256.toNat_le_toNat hb
      omega
    · exact fun w σ' b' hh => ⟨fun _ => hh, fun _ => no_ok (by decide)⟩

theorem spend_ok (h : SpendOk β₀ xs σ b) : Walk β₀ e spend xs σ b := by
  obtain ⟨a, c, s, x, ys, rfl, hsol, hs, hbook⟩ := h
  unfold Walk spend
  simp -implicitDefEqProofs only [walk_dup2, step_fact, walk_sload, walk_dup1, walk_swap0, walk_sub, walk_gt,
    walk_branch, walk_call, walk_add, walk_sstore]
  refine ⟨fun hgt => ?_, fun _ => no_ok (by decide)⟩
  have hs' : s ≤ σ.get (at_ .limit a) := B256.le_of_toNat_le_toNat hs
  have h1 : x ≤ σ.get (at_ .limit a) - s := not_lt.mp (gtCheck_zero.mp hgt)
  have h2 : x.toNat ≤ (σ.get (at_ .limit a)).toNat - s.toNat := by
    rw [← B256.toNat_sub_eq_of_le _ _ hs']; exact B256.toNat_le_toNat h1
  have hs2 : s.toNat ≤ (σ.get (at_ .limit a)).toNat := hs
  have hfit : s.toNat + x.toNat ≤ (book σ).limit a := by
    show _ ≤ (σ.get (at_ .limit a)).toNat
    omega
  have hadd : (x + s).toNat = s.toNat + x.toNat := by
    have := B256.toNat_lt (σ.get (at_ .limit a))
    rw [B256.toNat_add_eq_of_nof _ _ (by unfold B256.Nof; omega)]; omega
  have hbk : book (σ.set (at_ .spent a) (x + s)) = { book σ with
      spent := Function.update (book σ).spent a (s.toNat + x.toNat) } := by
    rw [book_fact, hadd]; rfl
  refine ⟨a, c, x, ys, rfl, ?_, ?_⟩
  · unfold Stor.Solvent at hsol ⊢
    rwa [sum_other σ (fun d => at_ne_adr .spent a d)]
  · rw [hbk]; exact fun h => hbook hfit h

theorem gate_ok (hf : β₀.Fair) (h : GateOk β₀ xs σ b) : Walk β₀ e gate xs σ b := by
  obtain ⟨a, c, x, ys, rfl, hsol, hsince⟩ := h
  have hfair : (book σ).Fair := hsince.elim fun _ hh => hh.fair hf
  have pays : x.toNat ≤ (book σ).coins a → (book σ).Lets a x.toNat (now e).toNat →
      Since β₀ (((book σ).note a x.toNat (now e).toNat).move a c x.toNat) := by
    intro h1 h2
    unfold Book.move
    split
    · exact hsince.step (.cash h1 h2)
    · exact hsince.step (.pay h1 h2)
  unfold Walk gate
  simp -implicitDefEqProofs only [walk_dup1, step_fact, walk_sload, walk_iszero, walk_branch, walk_call]
  constructor
  · intro hk0
    have hk : (book σ).keeper a ≠ 0 := fun h0 => by
      refine eqCheck_zero.mp hk0 (B256.toNat_inj _ _ ?_)
      rw [B256.toNat_zero]; exact h0
    simp -implicitDefEqProofs only [step_today, walk_dup2, step_fact, walk_dup0, walk_sload, walk_gt, walk_branch]
    constructor
    · -- the same day
      intro hd
      simp -implicitDefEqProofs only [walk_pop, walk_dup1, step_fact, walk_sload, walk_call]
      have hd' : ¬ (book σ).day a < (now e).toNat := fun h0 =>
        gtCheck_zero.mp hd (B256.lt_of_toNat_lt_toNat h0)
      refine ⟨a, c, _, x, ys, rfl, hsol, hfair a, fun h1 h2 => ?_⟩
      have h3 := pays h2 (fun _ => by unfold Book.soFar; rw [ite_eq_right hd']; exact h1)
      have h4 : (book σ).note a x.toNat (now e).toNat = { book σ with
          spent := Function.update (book σ).spent a
            ((σ.get (at_ .spent a)).toNat + x.toNat) } := by
        unfold Book.note Book.soFar
        rw [ite_eq_right hk, ite_eq_right hd', max_eq_left (Nat.le_of_not_lt hd'), Function.update_eq_self]
        rfl
      rwa [h4] at h3
    · -- a new day
      intro hd
      simp -implicitDefEqProofs only [walk_sstore, walk_push, walk_call]
      have hd' : (book σ).day a < (now e).toNat := by
        by_contra h0
        refine hd (gtCheck_zero.mpr fun h1 => h0 (B256.toNat_lt_toNat h1))
      have hbk : book (σ.set (at_ .day a) (now e)) = { book σ with
          day := Function.update (book σ).day a (now e).toNat } := by
        rw [book_fact]; rfl
      refine ⟨a, c, 0, x, ys, rfl, ?_, ?_, ?_⟩
      · unfold Stor.Solvent at hsol ⊢
        rwa [sum_other σ (fun d => at_ne_adr .day a d)]
      · rw [B256.toNat_zero]; exact Nat.zero_le _
      · rw [hbk, B256.toNat_zero]
        intro h1 h2
        have h3 := pays h2 (fun _ => by unfold Book.soFar; rw [ite_eq_left hd']; exact h1)
        have h4 : (book σ).note a x.toNat (now e).toNat = { book σ with
            day := Function.update (book σ).day a (now e).toNat
            spent := Function.update (book σ).spent a (0 + x.toNat) } := by
          unfold Book.note Book.soFar
          rw [ite_eq_right hk, ite_eq_left hd', max_eq_right (le_of_lt hd')]
        rwa [h4] at h3
  · intro hk0
    have hk : (book σ).keeper a = 0 := by
      by_contra h0
      refine hk0 (eqCheck_zero.mpr fun h1 => h0 ?_)
      show (σ.get (at_ .keeper a)).toNat = 0
      rw [h1, B256.toNat_zero]
    refine ⟨a, c, x, ys, rfl, hsol, fun h1 => ?_⟩
    have h2 := pays h1 (fun h => absurd hk h)
    unfold Book.note at h2
    rwa [ite_eq_left hk] at h2

/-! ## Setting a line -/

theorem flip_flag {n : B256} :
    (B256.eqCheck (B256.eqCheck (~~~ n) 0) 0 + n).toNat = bump n.toNat := by
  unfold bump lastTurn
  by_cases h : ~~~ n = 0
  · have hn : n = B256.max := by
      have h0 : ∀ u : UInt64, ~~~ u = 0 → u = UInt64.max := by
        intro u hu
        have h1 : ~~~ (~~~ u) = ~~~ (0 : UInt64) := by rw [hu]
        rw [UInt64.not_not] at h1
        rw [h1]; decide
      rcases n with ⟨⟨n1, n2⟩, ⟨n3, n4⟩⟩
      have h1 := h0 _ (congrArg (fun z : B256 => z.1.1) h)
      have h2 := h0 _ (congrArg (fun z : B256 => z.1.2) h)
      have h3 := h0 _ (congrArg (fun z : B256 => z.2.1) h)
      have h4 := h0 _ (congrArg (fun z : B256 => z.2.2) h)
      rw [h1, h2, h3, h4]; rfl
    subst hn
    decide
  · have hf : B256.eqCheck (B256.eqCheck (~~~ n) 0) 0 = 1 := by
      have h1 : B256.eqCheck (~~~ n) 0 = 0 := eqCheck_zero.mpr h
      rw [h1]; rfl
    have hm : n.toNat ≠ 2 ^ 256 - 1 := by
      intro hn
      apply h
      have : n = B256.max := B256.toNat_inj _ _ (hn.trans (by decide))
      rw [this]; decide
    have hlt := B256.toNat_lt n
    have h1 : (1 : B256).toNat = 1 := by decide
    rw [hf, ite_eq_right hm, B256.toNat_add_eq_of_nof _ _ (by
      unfold B256.Nof; rw [h1]; omega), h1]
    omega

theorem set_book {a k : Adr} {l t : B256} (hk : (book σ).keeper a = k.toNat) :
    book (afterSet σ a l t) = (book σ).set a k l.toNat t.toNat := by
  have hturn : ((((σ.set (at_ .limit a) l).set (at_ .day a) t).set (at_ .spent a) 0).get
      (at_ .turn a)) = σ.get (at_ .turn a) := by
    have h1 : ∀ F, F ≠ Fact.turn → at_ F a ≠ at_ .turn a := fun F hF h => hF (at_inj.mp h).1
    rw [get_set, ite_eq_right (h1 _ (by decide)), get_set, ite_eq_right (h1 _ (by decide)), get_set,
      ite_eq_right (h1 _ (by decide))]
  unfold afterSet
  simp -implicitDefEqProofs only [hturn]
  rw [book_fact, book_fact, book_fact, book_fact, flip_flag]
  unfold Book.set
  rw [← hk, Function.update_eq_self, B256.toNat_zero]
  simp [book]

theorem set_solvent {a : Adr} {l t v : B256} (h : Stor.Solvent σ v b) :
    Stor.Solvent (afterSet σ a l t) v b := by
  unfold Stor.Solvent at h ⊢
  unfold afterSet
  simp -implicitDefEqProofs only []
  rw [sum_other _ (fun d => at_ne_adr _ a d), sum_other _ (fun d => at_ne_adr _ a d),
    sum_other _ (fun d => at_ne_adr _ a d), sum_other _ (fun d => at_ne_adr _ a d)]
  exact h

theorem adr_toNat (a : Adr) : a.toB256.toNat = a.toNat := by
  rcases a with ⟨hi, lo⟩
  simp [Adr.toB256, B256.toNat, Adr.toNat, B128.toNat]

/-! ## Every function -/

theorem line_ok (h : Held β₀ σ b) : Walk β₀ e line xs σ b := by
  unfold Walk line
  apply step_notMine
  intro flag hflag
  simp -implicitDefEqProofs only [walk_branch, walk_call]
  refine ⟨fun h0 => ?_, fun _ => no_ok (by decide)⟩
  obtain ⟨h1, h2⟩ := hflag h0
  simp -implicitDefEqProofs only [step_arg, step_setLine, step_returnTrue]
  have hk : (book σ).keeper (argAdr e 0) = e.caller.toNat := by
    show (σ.get _).toNat = _
    rw [h1, adr_toNat]
  refine ⟨set_solvent h.1, ?_⟩
  show Since β₀ (book _)
  rw [set_book hk]
  exact h.2.step (.line (fun h3 => h2 (B256.toNat_inj _ _ (h3.trans B256.toNat_zero.symm))) hk)

theorem recall_ok (h : Held β₀ σ b) : Walk β₀ e «recall» xs σ b := by
  unfold Walk «recall»
  apply step_notMine
  intro flag hflag
  simp -implicitDefEqProofs only [walk_branch, walk_call]
  refine ⟨fun h0 => ?_, fun _ => no_ok (by decide)⟩
  obtain ⟨h1, h2⟩ := hflag h0
  simp -implicitDefEqProofs only [walk_push, step_setLine, walk_caller, walk_swap0, walk_dup0, walk_sload, walk_call]
  have hk : (book σ).keeper (argAdr e 0) = e.caller.toNat := by
    show (σ.get _).toNat = _
    rw [h1, adr_toNat]
  have hk0 : (book σ).keeper (argAdr e 0) ≠ 0 := fun h3 =>
    h2 (B256.toNat_inj _ _ (h3.trans B256.toNat_zero.symm))
  have hbk := set_book (σ := σ) (l := 0) (t := now e) hk
  refine ⟨argAdr e 0, e.caller, _, xs, rfl, set_solvent h.1, fun _ => ?_⟩
  have hcoins : ((afterSet σ (argAdr e 0) 0 (now e)).get (argAdr e 0).toB256).toNat =
      (book σ).coins (argAdr e 0) := by
    show (book (afterSet σ (argAdr e 0) 0 (now e))).coins _ = _
    rw [hbk]; rfl
  have hc : e.caller ≠ 0 := by
    intro h3
    apply hk0
    rw [hk, h3]; rfl
  rw [hbk, hcoins, B256.toNat_zero]
  unfold Book.move
  rw [ite_eq_right hc]
  exact h.2.step (.callBack hk0 hk)

theorem tie_ok (h : Held β₀ σ b) : Walk β₀ e tie xs σ b := by
  unfold Walk tie
  simp -implicitDefEqProofs only [step_addressArg, step_fact, walk_sload, walk_branch, walk_call]
  refine ⟨fun h0 => ?_, fun _ => no_ok (by decide)⟩
  simp -implicitDefEqProofs only [walk_push, step_mstoreAt, step_arg, walk_caller, pushList, List.map, prepend_cons',
    prepend_nil', walk_keccak]
  intro m
  apply step_signer h
  intro s b' hb
  apply step_wrongSigner
  intro flag
  simp -implicitDefEqProofs only [walk_branch, walk_call]
  refine ⟨fun _ => ?_, fun _ => no_ok (by decide)⟩
  simp -implicitDefEqProofs only [walk_caller, step_addressArg, step_fact, walk_sstore, step_arg, step_setLine,
    step_returnTrue]
  have hbk : book (σ.set (at_ .keeper (argAdr e 0)) e.caller.toB256) = { book σ with
      keeper := Function.update (book σ).keeper (argAdr e 0) e.caller.toNat } := by
    rw [book_fact, adr_toNat]; rfl
  have hk : (book (σ.set (at_ .keeper (argAdr e 0)) e.caller.toB256)).keeper (argAdr e 0) =
      e.caller.toNat := by rw [hbk]; simp
  refine ⟨set_solvent ?_, ?_⟩
  · have := hb.1
    unfold Stor.Solvent at this ⊢
    rwa [sum_other σ (fun d => at_ne_adr .keeper _ d)]
  · show Since β₀ (book _)
    rw [set_book hk, hbk]
    have : Book.set { book σ with
        keeper := Function.update (book σ).keeper (argAdr e 0) e.caller.toNat }
        (argAdr e 0) e.caller (Sevm.dataWord e (32 * 1 + 4)).toNat (now e).toNat =
        (book σ).set (argAdr e 0) e.caller (Sevm.dataWord e (32 * 1 + 4)).toNat (now e).toNat := by
      unfold Book.set; simp
    rw [this]
    refine hb.2.step (.tie ?_)
    show (σ.get _).toNat = 0
    rw [h0, B256.toNat_zero]

theorem pay_ok (h : Held β₀ σ b) : Walk β₀ e payWithSignature xs σ b := by
  unfold Walk payWithSignature
  simp -implicitDefEqProofs only [step_arg, walk_timestamp, walk_gt, walk_lt, walk_iszero, walk_branch, walk_call]
  refine ⟨fun _ => ⟨fun _ => ?_, fun _ => no_ok (by decide)⟩, fun _ => no_ok (by decide)⟩
  apply step_badPayee
  intro flag hflag
  simp -implicitDefEqProofs only [walk_branch, walk_call]
  refine ⟨fun h0 => ?_, fun _ => no_ok (by decide)⟩
  obtain ⟨c, hc, _⟩ := hflag h0
  rw [hc]
  simp -implicitDefEqProofs only [step_argCopy]
  apply step_hashKey
  intro v
  simp -implicitDefEqProofs only [walk_dup0, walk_sload, walk_branch, walk_call]
  refine ⟨fun _ => ?_, fun _ => no_ok (by decide)⟩
  simp -implicitDefEqProofs only [walk_push, walk_swap0, walk_sstore, step_mstoreAt, step_argCopy, pushList, List.map,
    prepend_cons', prepend_nil', walk_keccak]
  intro m
  apply step_signer (held_hashed used_tagged _ h)
  intro s b' hb
  apply step_wrongSigner
  intro flag
  simp -implicitDefEqProofs only [walk_branch, walk_call]
  refine ⟨fun _ => ?_, fun _ => no_ok (by decide)⟩
  simp -implicitDefEqProofs only [step_arg, walk_push, step_log2, step_addressArg, walk_call]
  exact ⟨_, c, _, xs, rfl, hb⟩

/-- Ether arrives and becomes coins. -/
theorem credit_ok {a : Adr} (h : (coinSpec β₀).Inv σ e.value b) :
    Walk β₀ e credit (a.toB256 :: xs) σ b := by
  unfold Walk credit
  simp -implicitDefEqProofs only [walk_dup0, walk_sload, walk_callvalue, walk_add, walk_dup1, walk_sstore,
    step_mstoreAt, walk_push, step_log2, step_returnTrue]
  have hsol := h.1
  unfold Stor.Solvent at hsol
  have h1 := sum_give σ a e.value
  have h2 := coin_le_sum σ a
  have h3 := B256.toNat_lt b
  refine ⟨?_, ?_⟩
  · show balSum _ + (0 : B256).toNat ≤ b.toNat
    rw [B256.toNat_zero]; omega
  · show Since β₀ (book _)
    rw [book_coin, B256.toNat_add_eq_of_nof _ _ (by unfold B256.Nof; omega), Nat.add_comm]
    exact h.2.step .deposit

theorem deposit_ok (h : (coinSpec β₀).Inv σ e.value b) : Walk β₀ e deposit xs σ b := by
  unfold Walk deposit
  rw [walk_caller]
  exact credit_ok h

theorem depositTo_ok (h : (coinSpec β₀).Inv σ e.value b) : Walk β₀ e depositTo xs σ b := by
  unfold Walk depositTo
  rw [step_arg]
  apply step_badPayee
  intro flag hflag
  simp -implicitDefEqProofs only [walk_branch, walk_call]
  refine ⟨fun h0 => ?_, fun _ => no_ok (by decide)⟩
  obtain ⟨c, hc, _⟩ := hflag h0
  rw [hc]
  exact credit_ok h

theorem fallback_ok (h : (coinSpec β₀).Inv σ e.value b) : Walk β₀ e fallback xs σ b := by
  unfold Walk fallback
  simp -implicitDefEqProofs only [walk_calldatasize, walk_iszero, walk_branch, walk_revert]
  exact fun _ => ⟨fun _ => trivial, fun _ => deposit_ok h⟩

theorem withdraw_ok (h : Held β₀ σ b) : Walk β₀ e withdraw xs σ b := by
  unfold Walk withdraw
  simp -implicitDefEqProofs only [walk_push, walk_caller, step_arg, walk_call]
  exact ⟨_, 0, _, xs, rfl, h⟩

theorem transfer_ok (h : Held β₀ σ b) : Walk β₀ e transfer xs σ b := by
  unfold Walk transfer
  rw [step_arg]
  apply step_badPayee
  intro flag hflag
  simp -implicitDefEqProofs only [walk_branch, walk_call]
  refine ⟨fun h0 => ?_, fun _ => no_ok (by decide)⟩
  obtain ⟨c, hc, _⟩ := hflag h0
  rw [hc]
  simp -implicitDefEqProofs only [walk_caller, step_arg, walk_call]
  exact ⟨_, c, _, xs, rfl, h⟩

theorem approve_ok (h : Held β₀ σ b) : Walk β₀ e approve xs σ b := by
  unfold Walk approve
  simp -implicitDefEqProofs only [walk_caller, step_mstoreAt, step_addressArg, step_arg]
  apply step_hashKey
  intro v
  simp -implicitDefEqProofs only [walk_sstore, step_argCopy, step_addressArg, walk_caller, walk_push, step_log2,
    step_returnTrue]
  exact held_hashed allowance_tagged _ h

theorem transferFrom_ok (h : Held β₀ σ b) : Walk β₀ e transferFrom xs σ b := by
  unfold Walk transferFrom
  rw [step_arg]
  apply step_badPayee
  intro flag hflag
  simp -implicitDefEqProofs only [walk_branch, walk_call]
  refine ⟨fun h0 => ?_, fun _ => no_ok (by decide)⟩
  obtain ⟨c, hc, _⟩ := hflag h0
  rw [hc]
  simp -implicitDefEqProofs only [step_addressArg, step_arg, walk_dup1, walk_caller, walk_eq, walk_branch, walk_call]
  refine ⟨fun _ => ?_, fun _ => ⟨_, c, _, xs, rfl, h⟩⟩
  simp -implicitDefEqProofs only [step_mstoreAt, walk_caller]
  apply step_hashKey
  intro v
  simp -implicitDefEqProofs only [walk_dup0, walk_sload, isMax, prepend_cons', prepend_nil', walk_not, walk_iszero,
    walk_branch, walk_pop, walk_call, walk_dup2, walk_dup1, walk_lt, walk_swap0, walk_sub,
    walk_sstore]
  exact ⟨fun _ => ⟨fun _ => ⟨_, c, _, xs, rfl, held_hashed allowance_tagged _ h⟩,
    fun _ => no_ok (by decide)⟩, fun _ => ⟨_, c, _, xs, rfl, h⟩⟩

theorem text_ok {s : String} (h : Held β₀ σ b) : Walk β₀ e (text s) xs σ b := by
  unfold Walk text returnMemoryRange
  simp -implicitDefEqProofs only [walk_push, walk_shl, pushList, List.map, prepend_cons', prepend_nil', step_mstoreAt,
    walk_return]
  exact h

theorem reads_ok (h : Held β₀ σ b) :
    Walk β₀ e name xs σ b ∧ Walk β₀ e symbol xs σ b ∧ Walk β₀ e version xs σ b ∧
    Walk β₀ e decimals xs σ b ∧ Walk β₀ e totalSupply xs σ b ∧ Walk β₀ e balanceOf xs σ b ∧
    Walk β₀ e allowance xs σ b ∧ Walk β₀ e authorizationState xs σ b ∧
    Walk β₀ e domainSeparator xs σ b ∧ Walk β₀ e lineOf xs σ b := by
  refine ⟨text_ok h, text_ok h, text_ok h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Walk decimals; rw [walk_push, step_retWord]; exact h
  · unfold Walk totalSupply; rw [walk_selfbalance]; intro _; rw [step_retWord]; exact h
  · unfold Walk balanceOf; rw [step_addressArg, walk_sload, step_retWord]; exact h
  · unfold Walk allowance
    simp -implicitDefEqProofs only [step_addressArg, step_mstoreAt]
    apply step_hashKey; intro _; rw [walk_sload, step_retWord]; exact h
  · unfold Walk authorizationState
    rw [step_argCopy]
    apply step_hashKey; intro _; rw [walk_sload, step_retWord]; exact h
  · unfold Walk domainSeparator
    apply step_domain; intro _; rw [step_retWord]; exact h
  · unfold Walk lineOf returnMemoryRange
    simp -implicitDefEqProofs only [prepend_append', step_addressArg, prepend_cons', prepend_nil', walk_dup0, step_fact,
      walk_sload, step_mstoreAt, pushList, List.map, walk_push, walk_return]
    exact h

theorem nonpayable_ok {f : Func} (h : (coinSpec β₀).Inv σ e.value b)
    (hf : Held β₀ σ b → Walk β₀ e f xs σ b) : Walk β₀ e (nonpayable f) xs σ b := by
  unfold Walk nonpayable
  simp -implicitDefEqProofs only [walk_callvalue, walk_iszero, walk_branch, walk_revert]
  exact ⟨fun _ => trivial, fun _ => hf ((coinSpec β₀).inv_forget h)⟩

theorem whole_ok {n : Nat} {f : Func} (hf : Walk β₀ e f xs σ b) : Walk β₀ e (whole n f) xs σ b := by
  unfold Walk whole
  simp -implicitDefEqProofs only [walk_push, walk_calldatasize, walk_lt, walk_branch, walk_revert]
  exact fun _ => ⟨fun _ => hf, fun _ => trivial⟩

/-- Every entry point is safe to call. -/
theorem entries_ok (h : (coinSpec β₀).Inv σ e.value b) :
    ∀ p ∈ entries, Walk β₀ e p.2 xs σ b := by
  have r := fun hh => reads_ok (e := e) (xs := xs) (β₀ := β₀) (σ := σ) (b := b) hh
  intro p hp
  simp -implicitDefEqProofs only [entries, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nonpayable_ok h fun hh => (r hh).1
  · exact nonpayable_ok h fun hh => whole_ok (approve_ok hh)
  · exact nonpayable_ok h fun hh => (r hh).2.2.2.2.1
  · exact nonpayable_ok h fun hh => whole_ok (transferFrom_ok hh)
  · exact nonpayable_ok h fun hh => whole_ok (withdraw_ok hh)
  · exact nonpayable_ok h fun hh => (r hh).2.2.2.1
  · exact nonpayable_ok h fun hh => (r hh).2.2.2.2.2.2.2.2.1
  · exact nonpayable_ok h fun hh => (r hh).2.2.1
  · exact nonpayable_ok h fun hh => whole_ok (r hh).2.2.2.2.2.1
  · exact nonpayable_ok h fun hh => whole_ok (r hh).2.2.2.2.2.2.2.2.2
  · exact nonpayable_ok h fun hh => (r hh).2.1
  · exact nonpayable_ok h fun hh => whole_ok (transfer_ok hh)
  · exact whole_ok (depositTo_ok h)
  · exact nonpayable_ok h fun hh => whole_ok (tie_ok hh)
  · exact nonpayable_ok h fun hh => whole_ok (line_ok hh)
  · exact nonpayable_ok h fun hh => whole_ok (recall_ok hh)
  · exact deposit_ok h
  · exact nonpayable_ok h fun hh => whole_ok (r hh).2.2.2.2.2.2.1
  · exact nonpayable_ok h fun hh => whole_ok (pay_ok hh)
  · exact nonpayable_ok h fun hh => whole_ok (r hh).2.2.2.2.2.2.2.1

/-! ## From the walk to the machine -/

theorem revertWith_ok {s : String} : Walk β₀ e (Func.revertWith s) xs σ b := by
  have hd : ∀ (l : List (B256 × Nat)) (f : Func), (∀ xs σ b, Walk β₀ e f xs σ b) →
      ∀ xs σ b, Walk β₀ e (prependStoresRev l f) xs σ b := by
    intro l
    induction l with
    | nil => exact fun f hf => hf
    | cons p l ih =>
      intro f hf
      apply ih
      intro xs σ b
      unfold Walk
      show walk e _ _ (pushB256 _ ::: pushB256 _ ::: mstore ::: f) xs σ b
      rw [walk_push, walk_push, walk_mstore]
      exact hf _ _ _
  unfold Func.revertWith Func.revertData
  apply hd
  intro xs σ b
  unfold Walk
  show walk e _ _ (pushB256 _ ::: pushB256 _ ::: Func.last .revert) xs σ b
  rw [walk_push, walk_push]
  trivial

theorem shared_ok (hf : β₀.Fair) (k : Nat) (f : Func)
    (hk : ((coinSpec β₀).prog.main :: coin.aux)[k]? = some f)
    (xs : List B256) (σ : Stor) (b : B256) (h : shared β₀ k xs σ b) : Walk β₀ e f xs σ b := by
  have hlen : k < 15 := by
    rcases List.getElem?_eq_some_iff.mp hk with ⟨h1, _⟩
    exact h1
  interval_cases k
  · exact h.elim
  · exact h.elim
  · cases hk; exact gate_ok hf h
  · cases hk; exact spend_ok h
  · cases hk; exact settle_ok h
  all_goals (cases hk; exact revertWith_ok)

theorem func_sound {ca : Adr} (hf : β₀.Fair) {f : Func}
    (h : ∀ (e : Sevm) (σ : Stor) (b : B256), (coinSpec β₀).Inv σ e.value b → Walk β₀ e f [] σ b) :
    (coinSpec β₀).FuncSoundNoMem ca coin.aux f := by
  intro sevm s r hfork hct hpre hih hrun
  refine walk_sound (c := coinSpec β₀) (Γ := shared β₀) rfl hfork hct hih
    (fun k f hk xs σ b hh => shared_ok hf k f hk xs σ b hh) hrun (xs := []) ?_
  exact ⟨nil_pref, h _ _ _ (hpre.inv.1 hct), hpre.code, hpre.side⟩

/-- **The code keeps to the rules**, at any address, for any caller, whatever
other contracts do in between. -/
theorem coin_preserves (ca : Adr) (hf : β₀.Fair) : (coinSpec β₀).Preserves ca := by
  refine ContractSpec.PreservesNoMem.preserves
    (ContractSpec.preservesNoMem_of_dispatch (k := fallbackAt) (funcs := entries)
      (aux := coin.aux) (fallback := fallback) rfl (by unfold entries; exact List.cons_ne_nil _ _)
      rfl ?_ ?_)
  · intro p hp
    exact func_sound hf fun e σ b h => entries_ok h p hp
  · exact func_sound hf fun e σ b h => fallback_ok h

/-! ## Over the life of a chain -/

/-- What the contract at `ca` has written down. -/
def bookAt (ca : Adr) (w : Jaune.State) : Book := book (w.getStor ca)

/-- A chain where the coin lives at `ca`. -/
structure Lives (ca : Adr) (w : Jaune.State) : Prop where
  code : some (w.getCode ca).toList = Prog.compile coin
  /-- There is less than 2^256 wei in the world. -/
  wei : SumNof w.bal
  /-- There is an ether for every coin. -/
  backed : balSum (w.getStor ca) ≤ (w.bal ca).toNat
  /-- No account is past its limit. -/
  fair : (bookAt ca w).Fair

/-- **Always backed, and only by the rules.** Take the coin on any chain, let any
blocks follow, and at the end there is still an ether for every coin, and the
book has moved only by the steps in `Creance/Rules.lean`. -/
theorem coin_forever {ca : Adr} {cfg : ChainConfig} {ch ch' : BlockChain}
    (reach : BlockChain.ReachUsing cfg ch ch')
    (forks : ∀ t f, cfg.forkAt t = .ok f → CoveredFork f)
    (h : Lives ca ch.state) :
    Lives ca ch'.state ∧ ∃ acts, History (bookAt ca ch.state) acts (bookAt ca ch'.state) := by
  have h' := ContractSpec.chainUsing_preserves_inv (c := coinSpec (bookAt ca ch.state)) ca
    (coin_preserves ca h.fair) cfg ch ch' reach
    ⟨h.code, h.wei, by
      refine ⟨?_, Since.refl⟩
      show balSum _ + (0 : B256).toNat ≤ _
      rw [B256.toNat_zero, Nat.add_zero]; exact h.backed⟩ forks
  have hs : Since (bookAt ca ch.state) (bookAt ca ch'.state) := h'.inv.2
  refine ⟨⟨h'.code, h'.side, ?_, hs.elim fun _ hh => hh.fair h.fair⟩, hs⟩
  have := h'.inv.1
  unfold Stor.Solvent at this
  rwa [B256.toNat_zero, Nat.add_zero] at this

/-- **The line holds on the chain.** If the keeper leaves an agent alone, then
whatever happens in between, the agent pays out at most its limit for each day. -/
theorem line_holds {ca : Adr} {cfg : ChainConfig} {ch ch' : BlockChain}
    (reach : BlockChain.ReachUsing cfg ch ch')
    (forks : ∀ t f, cfg.forkAt t = .ok f → CoveredFork f)
    (h : Lives ca ch.state) {agent : Adr} (tied : (bookAt ca ch.state).keeper agent ≠ 0) :
    ∃ acts, History (bookAt ca ch.state) acts (bookAt ca ch'.state) ∧
      ((∀ act ∈ acts, act.leaves agent) →
        paidBy agent acts ≤ (bookAt ca ch.state).limit agent *
          ((bookAt ca ch'.state).day agent - (bookAt ca ch.state).day agent + 1)) := by
  obtain ⟨_, acts, hh⟩ := coin_forever reach forks h
  exact ⟨acts, hh, fun hl => (hh.lineHolds h.fair tied hl).2.2.2⟩

/-- **What a keeper can see.** The count that the contract reports beside the line
hasn't moved, so nobody changed it. Then the agent's coins have gone down by at
most its limit for each day, whatever happened in between. -/
theorem line_seen {ca : Adr} {cfg : ChainConfig} {ch ch' : BlockChain}
    (reach : BlockChain.ReachUsing cfg ch ch')
    (forks : ∀ t f, cfg.forkAt t = .ok f → CoveredFork f)
    (h : Lives ca ch.state) {agent : Adr} (tied : (bookAt ca ch.state).keeper agent ≠ 0)
    (same : (bookAt ca ch'.state).turn agent = (bookAt ca ch.state).turn agent)
    (room : (bookAt ca ch.state).turn agent ≠ lastTurn) :
    (bookAt ca ch.state).coins agent ≤ (bookAt ca ch'.state).coins agent +
      (bookAt ca ch.state).limit agent *
        ((bookAt ca ch'.state).day agent - (bookAt ca ch.state).day agent + 1) := by
  obtain ⟨_, acts, hh⟩ := coin_forever reach forks h
  exact hh.seen h.fair tied same room

/-- A new contract starts out right. -/
theorem fresh {ca : Adr} {w : Jaune.State} (code : some (w.getCode ca).toList = Prog.compile coin)
    (wei : SumNof w.bal) (empty : ∀ k, (w.getStor ca).get k = 0) : Lives ca w := by
  refine ⟨code, wei, ?_, ?_⟩
  · have h1 : Stor.rest (w.getStor ca) = fun _ => 0 := funext fun a => empty _
    have h2 : ∀ n, sumBelow (fun _ : Adr => (0 : B256)) n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [sumBelow_succ, ih]; rfl
    have h3 : balSum (w.getStor ca) = 0 := by
      unfold balSum; rw [h1]; exact h2 _
    rw [h3]; exact Nat.zero_le _
  · intro a
    show ((w.getStor ca).get _).toNat ≤ ((w.getStor ca).get _).toNat
    rw [empty, empty]

end Creance
