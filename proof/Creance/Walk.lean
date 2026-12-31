import Blanc.CommonProofs
import Blanc.Ladder
import Blanc.StaticCallStorage

/-!
# Walking the code

`walk` follows a program one instruction at a time and says what must be true
at the start for the ending to be right. It keeps three things in view: the
known top of the stack, the contract's storage, and the ether it holds.
`walk_sound` ties it to real runs of the machine.
-/

namespace Creance

open Blanc Jaune

/-- A claim about the known top of the stack, the storage and the ether held. -/
abbrev Claim := List B256 → Stor → B256 → Prop

/-- The new stack, for instructions whose result we follow. -/
def result (e : Sevm) : Rinst → List B256 → Option (List B256)
  | .add, x :: y :: xs => some ((x + y) :: xs)
  | .sub, x :: y :: xs => some ((x - y) :: xs)
  | .div, x :: y :: xs => some ((x / y) :: xs)
  | .lt, x :: y :: xs => some ((x <? y) :: xs)
  | .gt, x :: y :: xs => some ((x >? y) :: xs)
  | .eq, x :: y :: xs => some ((x =? y) :: xs)
  | .iszero, x :: xs => some ((x =? 0) :: xs)
  | .and, x :: y :: xs => some ((x &&& y) :: xs)
  | .or, x :: y :: xs => some ((x ||| y) :: xs)
  | .not, x :: xs => some ((~~~ x) :: xs)
  | .shl, x :: y :: xs => some ((y <<< x.toNat) :: xs)
  | .caller, xs => some (e.caller.toB256 :: xs)
  | .callvalue, xs => some (e.value :: xs)
  | .address, xs => some (e.currentTarget.toB256 :: xs)
  | .timestamp, xs => some (e.benvStat.time :: xs)
  | .calldataload, x :: xs => some (Sevm.dataWord e x :: xs)
  | .dup n, xs => (xs[n.val]?).map (· :: xs)
  | .swap n, xs => Jaune.List.swap xs n.val
  | .pop, _ :: xs => some xs
  | .mstore, _ :: _ :: xs => some xs
  | .calldatacopy, _ :: _ :: _ :: xs => some xs
  | .log n, xs => if n.val + 2 ≤ xs.length then some (xs.drop (n.val + 2)) else none
  | _, _ => none

/-- The stack below the result, for instructions that push something we don't follow. -/
def below : Rinst → List B256 → Option (List B256)
  | .gas, xs => some xs
  | .chainid, xs => some xs
  | .calldatasize, xs => some xs
  | .selfbalance, xs => some xs
  | .mload, _ :: xs => some xs
  | .keccak256, _ :: _ :: xs => some xs
  | _, _ => none

/-- What one instruction asks for. `Held σ b` is the claim that must hold
whenever somebody else's code runs. -/
def ask (e : Sevm) (Held : Stor → B256 → Prop) (Q : Claim) : Ninst → Claim
  | .push bs _, xs, σ, b => Q (bs.toB256 :: xs) σ b
  | .reg .sload, x :: xs, σ, b => Q (σ.get x :: xs) σ b
  | .reg .sstore, x :: y :: xs, σ, b => Q xs (σ.set x y) b
  | .reg r, xs, σ, b =>
      match result e r xs with
      | some ys => Q ys σ b
      | none =>
        match below r xs with
        | some ys => ∀ v, Q (v :: ys) σ b
        | none => False
  | .exec .staticcall, _ :: _ :: _ :: _ :: _ :: _ :: xs, σ, b =>
      Held σ b ∧ ∀ v b', Held σ b' → Q (v :: xs) σ b'
  | .exec .call, _ :: _ :: v :: _ :: _ :: _ :: _ :: xs, σ, b =>
      Q (0 :: xs) σ b ∧
      (v ≤ b → Held σ (b - v) ∧ ∀ w σ' b', Held σ' b' → Q (w :: xs) σ' b')
  | _, _, _, _ => False

/-- What a program asks for. `Γ k` is the claim proved for shared code `k`. -/
def walk (e : Sevm) (Held : Stor → B256 → Prop) (Γ : Nat → Claim) : Func → Claim
  | .last .stop => fun _ σ b => Held σ b
  | .last .return_ => fun _ σ b => Held σ b
  | .last .revert => fun _ _ _ => True
  | .last .selfdestruct => fun _ _ _ => False
  | .next i f => ask e Held (walk e Held Γ f) i
  | .branch f g => fun xs σ b =>
      match xs with
      | x :: xs => (x = 0 → walk e Held Γ f xs σ b) ∧ (x ≠ 0 → walk e Held Γ g xs σ b)
      | [] => False
  | .call k => Γ k

/-! ## Each instruction does what `ask` says -/

theorem swap_pref {n : Nat} : ∀ {xs ys stk stk' : List B256},
    Jaune.List.swap xs n = some ys → Jaune.List.swap stk n = some stk' →
    (xs <<+ stk) → (ys <<+ stk') := by
  intro xs ys stk stk' h1 h2 hp
  rcases hp with ⟨t, ht⟩
  cases xs with
  | nil => simp [Jaune.List.swap] at h1
  | cons x xs =>
    have ht' : stk = x :: (xs ++ t) := ht
    subst ht'
    simp only [Jaune.List.swap, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h1 h2
    rcases h1 with ⟨y, hy, rfl⟩
    rcases h2 with ⟨z, hz, rfl⟩
    have hlt : n < xs.length := by
      by_contra hc
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hy
      cases hy
    rw [List.getElem?_append_left hlt, hy] at hz
    cases hz
    refine ⟨t, ?_⟩
    show y :: (xs ++ t).set n x = (y :: xs.set n x) ++ t
    rw [List.set_append_left _ _ hlt]
    rfl

theorem drop_pref {zs s t xs : List B256} (h : Stack.Pop zs s t) (hp : xs <<+ s)
    (hl : zs.length ≤ xs.length) : (xs.drop zs.length <<+ t) := by
  have h' : s = zs ++ t := h
  rcases hp with ⟨u, hu⟩
  have hu' : s = xs ++ u := hu
  refine ⟨u, ?_⟩
  show t = xs.drop zs.length ++ u
  have : t = (zs ++ t).drop zs.length := by simp
  rw [this, ← h', hu', List.drop_append_of_le_length hl]

theorem result_sound {e : Sevm} {s s' : Devm} {r : Rinst} {xs ys : List B256}
    (run : Ninst.Run e s (.reg r) s') (hp : xs <<+ s.stack)
    (h : result e r xs = some ys) : ys <<+ s'.stack := by
  cases r <;> try (simp only [result, reduceCtorEq] at h)
  case add => rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp at h; subst h; exact prefix_of_add run hp
  case sub => rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp at h; subst h; exact prefix_of_sub run hp
  case div => rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp at h; subst h; exact prefix_of_div run hp
  case lt => rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp at h; subst h; exact prefix_of_lt run hp
  case gt => rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp at h; subst h; exact prefix_of_gt run hp
  case eq => rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp at h; subst h; exact prefix_of_eq run hp
  case and => rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp at h; subst h; exact prefix_of_and run hp
  case or => rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp at h; subst h; exact prefix_of_or run hp
  case shl => rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp at h; subst h; exact prefix_of_shl run hp
  case iszero => rcases xs with _ | ⟨x, xs⟩ <;> simp at h; subst h; exact prefix_of_iszero run hp
  case not => rcases xs with _ | ⟨x, xs⟩ <;> simp at h; subst h; exact prefix_of_not run hp
  case caller => simp at h; subst h; exact prefix_of_push (of_run_caller run) hp
  case callvalue => simp at h; subst h; exact prefix_of_push (of_run_callvalue run) hp
  case address => simp at h; subst h; exact prefix_of_push (of_run_address run) hp
  case timestamp => simp at h; subst h; exact prefix_of_timestamp hp run
  case calldataload =>
    rcases xs with _ | ⟨x, xs⟩ <;> simp at h; subst h; exact prefix_of_calldataload_val run hp
  case dup n =>
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨x, hx, rfl⟩
    rcases of_run_dup run with ⟨y, hy, hb⟩
    rcases hp with ⟨t, ht⟩
    have ht' : s.stack = xs ++ t := ht
    have hlt : n.val < xs.length := by
      by_contra hc
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hx
      cases hx
    rw [ht', List.getElem?_append_left hlt, hx] at hy
    cases hy
    exact prefix_of_push hb ⟨t, ht⟩
  case swap n => exact swap_pref h (of_run_swap run) hp
  case pop => rcases xs with _ | ⟨x, xs⟩ <;> simp at h; subst h; exact prefix_of_pop (of_run_pop run) hp
  case mstore =>
    rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp at h; subst h; exact prefix_of_mstore run hp
  case calldatacopy =>
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, xs⟩⟩⟩ <;> simp at h; subst h
    exact prefix_of_calldatacopy run hp
  case log n =>
    split at h
    · rename_i hl
      cases h
      rcases of_run_log run with ⟨zs, hz, hpop⟩
      rw [← hz] at hl ⊢
      exact drop_pref hpop hp hl
    · cases h

theorem below_sound {e : Sevm} {s s' : Devm} {r : Rinst} {xs ys : List B256}
    (run : Ninst.Run e s (.reg r) s') (hp : xs <<+ s.stack)
    (h : below r xs = some ys) : ∃ v, (v :: ys) <<+ s'.stack := by
  cases r <;> try (simp only [below, reduceCtorEq] at h)
  case gas =>
    simp at h; subst h; rcases of_run_gas run with ⟨v, hb⟩; exact ⟨v, prefix_of_push hb hp⟩
  case chainid =>
    simp at h; subst h
    rcases of_run_reg run with ⟨pc, run'⟩
    simp only [Rinst.run, Rinst.runCore] at run'
    exact ⟨_, prefix_of_push (Devm.pushBurn_of_pushItem run') hp⟩
  case calldatasize =>
    simp at h; subst h; exact ⟨_, prefix_of_push (of_run_calldatasize run) hp⟩
  case selfbalance =>
    simp at h; subst h; exact ⟨_, prefix_of_push_stack (of_run_selfbalance_stack run) hp⟩
  case mload => rcases xs with _ | ⟨x, xs⟩ <;> simp at h; subst h; exact prefix_of_mload run hp
  case keccak256 =>
    rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp at h; subst h; exact prefix_of_keccak256 run hp

/-! ## Other people's code

A payment out hands control to a stranger, who may call back in. The deeper
calls are covered by the induction in `ih`. -/

section Outside

theorem sub_zero' (x : B256) : x - 0 = x := by
  have h : (0 : B256) ≤ x :=
    B256.le_of_toNat_le_toNat (by rw [B256.toNat_zero]; exact Nat.zero_le _)
  apply B256.toNat_inj
  rw [B256.toNat_sub_eq_of_le _ _ h, B256.toNat_zero, Nat.sub_zero]

variable (c : ContractSpec) {ca : Adr} {e : Sevm} {s : Devm}

private theorem post_of_child
    {msg : Msg} {xl : Xlot} {child : Devm} {dest na : Adr} {v : B256} {deleg : Bool}
    {code : ByteArray}
    (ih : Exec.InvDepth e.depth ca c.prog (c.PreWf ca) (c.Post ca))
    (hcode : some (s.getCode ca).toList = Prog.compile c.prog)
    (hside : c.Side s.getBal)
    (hinv : c.Inv (Devm.getStor s ca) 0 (s.getBal ca - v))
    (hstate : msg.benv.state = s.state) (hstv : msg.shouldTransferValue = true)
    (hcaller : msg.caller = ca) (hvalue : msg.value = v) (hto : msg.currentTarget = dest)
    (hna : msg.codeAddress = some na) (hcodeEq : msg.code = code)
    (hdeleg : (getDelegatedCodeAddress (s.getCode dest) = none ∧
        na = dest ∧ code = s.getCode dest ∧ deleg = false) ∨
      (∃ d, getDelegatedCodeAddress (s.getCode dest) = some d ∧
        na = d ∧ code = s.getCode d ∧ deleg = true))
    (hfill : Xlot.Filled xl) (hpm : ProcessMessage msg xl (.ok child))
    (hclean : child.error.isSome = false)
    (hdepth : msg.depth < e.depth) (hfork : CoveredFork msg.benv.stat.fork) :
    c.Side child.getBal ∧ c.Inv (Devm.getStor child ca) 0 (child.getBal ca) := by
  obtain ⟨r0, hbody, hset⟩ := ProcessMessage.iff_body.mp hpm
  unfold FrameBody at hbody
  rcases hbt : msg.benvAfterTransfer with err | benv <;> rw [hbt] at hbody
  · rw [hbody.2, processMessage.settle_error] at hset
    cases hset
  have hexec : ExecuteCode (msg.withBenv benv) xl r0 := hbody
  rcases of_benvAfterTransfer hstv hbt with ⟨mid, hsub, hbenv⟩
  rw [hstate, hcaller, hvalue] at hsub
  have hbs : benv.state = mid.addBal dest v := by
    rw [hbenv, hto, hvalue]; rfl
  have hpre : c.Pre ca (initSevm (msg.withBenv benv)) (initDevm (msg.withBenv benv)) :=
    ContractSpec.Pre.child_of_outbound_transfer (st := s.state) (st_mid := mid)
      (target := dest) (value := v) hcode hside hinv hsub hbs hto hvalue
  obtain ⟨d2, hr0, hsettle⟩ := processMessage.settle_ok_cases hset.symm
  subst hr0
  rcases hsettle with ⟨herr, heq⟩ | ⟨herr, heq⟩
  · have : child.error.isSome = true := by rw [← heq]; exact herr
    rw [hclean] at this
    cases this
  rw [heq] at hexec herr
  have hpost : c.Post ca (initSevm (msg.withBenv benv)) child := by
    have hna' : (msg.withBenv benv).codeAddress = some na := hna
    rcases of_executeCode_someCode hna' hexec with
      ⟨_, _, hhandle⟩ | ⟨_, exn, hxl, hhandle⟩
    · have hst : child.state = (initDevm (msg.withBenv benv)).state :=
        state_of_executePrecomp_ok hhandle herr
      exact c.post_of_pre (hpre.state_eq hst)
    · have hexn : exn = .ok child := exec_ok_of_handleError hhandle herr
      rw [hxl, hexn] at hfill
      obtain ⟨hchild⟩ := hfill
      have hat : Prog.At c.prog ca 0 (initSevm (msg.withBenv benv))
          (initDevm (msg.withBenv benv)) := by
        refine ⟨hpre.code, fun ht => ⟨?_, rfl⟩⟩
        have htc : dest = ca := hto.symm.trans ht
        change some msg.code.toList = Prog.compile c.prog
        rw [hcodeEq]
        rcases hdeleg with ⟨_, _, hself, _⟩ | ⟨d, hsome, _, _, _⟩
        · rw [hself, htc]; exact hcode
        · exfalso
          apply not_delegation_of_compile hcode
          unfold getDelegatedCodeAddress at hsome
          split at hsome
          · rename_i hv
            rw [htc] at hv
            exact hv
          · cases hsome
      have hf : CoveredFork (initSevm (msg.withBenv benv)).benvStat.fork := by
        rw [initSevm_benvStat, Msg.withBenv_benvStat, benvAfterTransfer_stat hbt]
        exact hfork
      exact ih 0 _ _ (.ok child) hchild hdepth hat hf ⟨hpre, fun _ => Mem.wf_empty⟩
  exact ⟨hpost.side, hpost.inv⟩

theorem call_sound {sf : Devm} {g dest v ii is oi os : B256} {xs : Stack}
    (ht : e.currentTarget = ca)
    (ih : Exec.InvDepth e.depth ca c.prog (c.PreWf ca) (c.Post ca))
    (hp : (g :: dest :: v :: ii :: is :: oi :: os :: xs) <<+ s.stack)
    (hcode : some (s.getCode ca).toList = Prog.compile c.prog)
    (hside : c.Side s.getBal)
    (hinv : v ≤ s.getBal ca → c.Inv (Devm.getStor s ca) 0 (s.getBal ca - v))
    (run : Ninst.Run e s Ninst.call sf) (hfork : CoveredFork e.benvStat.fork) :
    (((0 : B256) :: xs <<+ sf.stack) ∧ Devm.getStor sf ca = Devm.getStor s ca ∧
      sf.getBal ca = s.getBal ca) ∨
    (v ≤ s.getBal ca ∧ ((1 : B256) :: xs <<+ sf.stack) ∧
      c.Inv (Devm.getStor sf ca) 0 (sf.getBal ca)) := by
  rcases of_run_call_val_with_depth hp run hfork with
    ⟨h0, hw⟩ |
    ⟨parent, child, xl, deleg, na, code, avail, hdepth, hstack, hstate, _, hdeleg,
      hfill, hpm, hclean, _, hsf, _, _, hsfs⟩
  · exact .inl ⟨h0, (hw.getStor ca).symm, (hw.getBal ca).symm⟩
  · right
    have hle : v ≤ s.getBal ca := by
      obtain ⟨r0, hbody, hset⟩ := ProcessMessage.iff_body.mp hpm
      unfold FrameBody at hbody
      split at hbody
      · rw [hbody.2, processMessage.settle_error] at hset
        cases hset
      · rename_i benv hbt
        rcases of_benvAfterTransfer (by rfl) hbt with ⟨mid, hsub, _⟩
        change parent.state.subBal e.currentTarget v = some mid at hsub
        rw [hstate, ht] at hsub
        exact (of_state_transfer_fields (callee := dest.toAdr) hsub).2.2.1
    refine ⟨hle, ?_, ?_⟩
    · rw [hstack] at hp
      rw [hsfs]
      rcases hp with ⟨t, ht'⟩
      refine ⟨t, ?_⟩
      have h7 : parent.stack = xs ++ t := by
        have : g :: dest :: v :: ii :: is :: oi :: os :: parent.stack
          = g :: dest :: v :: ii :: is :: oi :: os :: (xs ++ t) := ht'
        simpa using this
      show (1 : B256) :: parent.stack = ((1 : B256) :: xs) ++ t
      rw [h7]; rfl
    · have h := post_of_child c (dest := dest.toAdr) (na := na) (v := v) (deleg := deleg)
        (code := code) ih hcode hside (hinv hle) hstate rfl ht rfl rfl rfl rfl hdeleg
        hfill hpm hclean (by change e.depth - 1 < e.depth; omega)
        (by rw [callMsg_stat]; exact hfork)
      rw [getStor_eq_of_state_eq hsf ca, getBal_eq_of_state_eq hsf ca]
      exact h.2

theorem staticcall_sound {sf : Devm} {g dest ii is oi os : B256} {xs : Stack}
    (ht : e.currentTarget = ca)
    (ih : Exec.InvDepth e.depth ca c.prog (c.PreWf ca) (c.Post ca))
    (hp : (g :: dest :: ii :: is :: oi :: os :: xs) <<+ s.stack)
    (hcode : some (s.getCode ca).toList = Prog.compile c.prog)
    (hside : c.Side s.getBal)
    (hinv : c.Inv (Devm.getStor s ca) 0 (s.getBal ca))
    (run : Ninst.Run e s Ninst.staticcall sf) (hfork : CoveredFork e.benvStat.fork) :
    ∃ v, (v :: xs <<+ sf.stack) ∧ Devm.getStor sf ca = Devm.getStor s ca ∧
      c.Inv (Devm.getStor s ca) 0 (sf.getBal ca) := by
  have hst : Devm.getStor sf ca = Devm.getStor s ca :=
    (congrFun (Ninst.staticcall_inv_getStor_exact hfork run) ca).symm
  rcases of_run_staticcall_val_with_depth hp run hfork with
    ⟨h0, hw, _⟩ |
    ⟨parent, child, xl, deleg, na, code, avail, hdepth, hstack, hstate, _, hdeleg,
      hfill, hpm, hclean, _, hsf, _, _, hsfs⟩
  · exact ⟨0, h0, hst, by rw [← hw.getBal ca]; exact hinv⟩
  · refine ⟨1, ?_, hst, ?_⟩
    · rw [hstack] at hp
      rw [hsfs]
      rcases hp with ⟨t, ht'⟩
      refine ⟨t, ?_⟩
      have h7 : parent.stack = xs ++ t := by
        have : g :: dest :: ii :: is :: oi :: os :: parent.stack
          = g :: dest :: ii :: is :: oi :: os :: (xs ++ t) := ht'
        simpa using this
      show (1 : B256) :: parent.stack = ((1 : B256) :: xs) ++ t
      rw [h7]; rfl
    · have h := post_of_child c (dest := dest.toAdr) (na := na) (v := 0) (deleg := deleg)
        (code := code) ih hcode hside (by rw [sub_zero']; exact hinv)
        hstate rfl ht rfl rfl rfl rfl hdeleg
        hfill hpm hclean (by change e.depth - 1 < e.depth; omega)
        (by rw [callMsg_stat]; exact hfork)
      rw [← hst, getStor_eq_of_state_eq hsf ca, getBal_eq_of_state_eq hsf ca]
      exact h.2

end Outside

/-! ## The walk is sound -/

/-- What we carry from step to step. -/
structure Known (c : ContractSpec) (ca : Adr) (Q : Claim) (s : Devm) (xs : List B256) : Prop where
  top : xs <<+ s.stack
  claim : Q xs (Devm.getStor s ca) (s.getBal ca)
  code : some (s.getCode ca).toList = Prog.compile c.prog
  side : c.Side s.getBal

theorem code_kept {c : ContractSpec} {ca : Adr} {e : Sevm} {s s' : Devm} {i : Ninst}
    (run : Ninst.Run e s i s')
    (h : some (s.getCode ca).toList = Prog.compile c.prog) :
    some (s'.getCode ca).toList = Prog.compile c.prog := by
  have hp := Ninst.effect_of_effectRec codePreserve_refl_trans.1 codePreserve_refl_trans.2
    Ninst.codePreserve_effectRec Jinst.codePreserve_effect Linst.codePreserve_effect i run
  rw [hp ca ?_]
  · exact h
  · intro hnil
    rw [hnil] at h
    exact Prog.compile_ne_nil h.symm

theorem ask_sound {c : ContractSpec} {ca : Adr} {e : Sevm} {s s' : Devm} {i : Ninst}
    {Q : Claim} {xs : List B256}
    (hs : c.Side = SumNof)
    (hfork : CoveredFork e.benvStat.fork) (ht : e.currentTarget = ca)
    (ih : Exec.InvDepth e.depth ca c.prog (c.PreWf ca) (c.Post ca))
    (run : Ninst.Run e s i s')
    (h : Known c ca (ask e (fun σ b => c.Inv σ 0 b) Q i) s xs) :
    ∃ ys, Known c ca Q s' ys := by
  have hcode := code_kept run h.code
  have hside : c.Side s'.getBal := by
    have := h.side
    rw [hs] at this ⊢
    exact Ninst.preserves_nof run this
  suffices H : ∃ ys, (ys <<+ s'.stack) ∧ Q ys (Devm.getStor s' ca) (s'.getBal ca) by
    rcases H with ⟨ys, h1, h2⟩
    exact ⟨ys, h1, h2, hcode, hside⟩
  have hc := h.claim
  have hp := h.top
  cases i with
  | dupn _ => simp [ask] at hc
  | swapn _ => simp [ask] at hc
  | exchange _ => simp [ask] at hc
  | push bs hl =>
    have hb := of_run_push run
    refine ⟨_, prefix_of_push hb hp, ?_⟩
    rw [← show Devm.getStor s ca = Devm.getStor s' ca from
        (getStor_eq_of_state_eq hb.state.symm ca).symm,
      ← show s.getBal ca = s'.getBal ca from
        (getBal_eq_of_state_eq hb.state.symm ca).symm]
    exact hc
  | reg r =>
    have hbal : s.getBal = s'.getBal := by
      rcases of_run_reg run with ⟨pc, run'⟩; exact Rinst.preserves_bal run'
    by_cases hss : r = .sstore
    · subst hss
      rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩
      · simp [ask, result, below] at hc
      · simp [ask, result, below] at hc
      · refine ⟨xs, prefix_of_sstore run hp, ?_⟩
        have hset := sstore_getStor_set run hp
        rw [ht] at hset
        rw [hset, ← hbal]
        exact hc
    · have hstor : Devm.getStor s = Devm.getStor s' := by
        rcases of_run_reg run with ⟨pc, run'⟩; exact Rinst.preserves_stor hss run'
      by_cases hsl : r = .sload
      · subst hsl
        rcases xs with _ | ⟨x, xs⟩
        · simp [ask, result, below] at hc
        · rcases prefix_of_sload run hp with ⟨y, hy, rfl⟩
          refine ⟨_, hy, ?_⟩
          rw [← hstor, ← hbal, ht]
          exact hc
      · have hc' : (match result e r xs with
            | some ys => Q ys (Devm.getStor s ca) (s.getBal ca)
            | none =>
              match below r xs with
              | some ys => ∀ v, Q (v :: ys) (Devm.getStor s ca) (s.getBal ca)
              | none => False) := by
          cases r <;> first | exact hc | exact absurd rfl hsl | exact absurd rfl hss
        rw [← hstor, ← hbal]
        cases hr : result e r xs with
        | some ys =>
          rw [hr] at hc'
          exact ⟨ys, result_sound run hp hr, hc'⟩
        | none =>
          rw [hr] at hc'
          cases hb : below r xs with
          | none => rw [hb] at hc'; exact hc'.elim
          | some ys =>
            rw [hb] at hc'
            rcases below_sound run hp hb with ⟨v, hv⟩
            exact ⟨_, hv, hc' v⟩
  | exec x =>
    cases x with
    | create => simp [ask] at hc
    | callcode => simp [ask] at hc
    | delegatecall => simp [ask] at hc
    | create2 => simp [ask] at hc
    | staticcall =>
      rcases xs with _ | ⟨g, _ | ⟨dest, _ | ⟨ii, _ | ⟨is, _ | ⟨oi, _ | ⟨os, xs⟩⟩⟩⟩⟩⟩ <;>
        try (simp [ask] at hc; done)
      rcases staticcall_sound c ht ih hp h.code h.side hc.1 run hfork with ⟨v, h1, h2, h3⟩
      exact ⟨_, h1, by rw [h2]; exact hc.2 v _ h3⟩
    | call =>
      rcases xs with _ | ⟨g, _ | ⟨dest, _ | ⟨v, _ | ⟨ii, _ | ⟨is, _ | ⟨oi, _ | ⟨os, xs⟩⟩⟩⟩⟩⟩⟩ <;>
        try (simp [ask] at hc; done)
      rcases call_sound c ht ih hp h.code h.side (fun hle => (hc.2 hle).1) run hfork with
        ⟨h1, h2, h3⟩ | ⟨hle, h1, h2⟩
      · exact ⟨_, h1, by rw [h2, h3]; exact hc.1⟩
      · exact ⟨_, h1, (hc.2 hle).2 _ _ _ h2⟩

/-- Every successful run from a state that meets the claim ends with the
books in order. -/
theorem walk_sound {c : ContractSpec} {ca : Adr} {e : Sevm} {fs : List Func}
    {Γ : Nat → Claim}
    (hs : c.Side = SumNof)
    (hfork : CoveredFork e.benvStat.fork) (ht : e.currentTarget = ca)
    (ih : Exec.InvDepth e.depth ca c.prog (c.PreWf ca) (c.Post ca))
    (hΓ : ∀ k f, fs[k]? = some f → ∀ xs σ b, Γ k xs σ b →
      walk e (fun σ b => c.Inv σ 0 b) Γ f xs σ b)
    {s r : Devm} {f : Func} (run : Func.Run fs e s f r) :
    ∀ {xs}, Known c ca (walk e (fun σ b => c.Inv σ 0 b) Γ f) s xs → c.Post ca e r := by
  induction run with
  | zero pop _ ihr =>
    rename_i s1 s2 f g r2 _
    intro xs h
    have hst := pop.stack
    simp only [Stack.Pop, Split, List.nil_append, List.cons_append] at hst
    have hc := h.claim
    rcases xs with _ | ⟨x, xs⟩
    · simp [walk] at hc
    have hx : x = 0 := pref_head_unique h.top (by rw [hst]; exact pref_append [0] _)
    have htop := h.top
    rw [hst, hx] at htop
    refine ihr (xs := xs) ⟨cons_pref_cons_inv htop, ?_, ?_, ?_⟩
    · rw [getStor_eq_of_state_eq pop.state.symm ca, getBal_eq_of_state_eq pop.state.symm ca]
      exact hc.1 hx
    · have : s2.getCode ca = s1.getCode ca := by
        unfold Devm.getCode Devm.getAcct; rw [pop.state]
      rw [this]; exact h.code
    · have : s2.getBal = s1.getBal := funext (getBal_eq_of_state_eq pop.state.symm)
      rw [this]; exact h.side
  | succ hw pop burn _ ihr =>
    rename_i s1 w s2 f g s3 r2 _
    intro xs h
    have hst := pop.stack
    simp only [Stack.Pop, Split, List.nil_append, List.cons_append] at hst
    have hc := h.claim
    rcases xs with _ | ⟨x, xs⟩
    · simp [walk] at hc
    have hx : x = w := pref_head_unique h.top (by rw [hst]; exact pref_append [w] _)
    have htop := h.top
    rw [hst, hx] at htop
    have hstate : s3.state = s1.state := (pop.state.trans burn.state).symm
    refine ihr (xs := xs) ⟨?_, ?_, ?_, ?_⟩
    · rw [← burn.stack]; exact cons_pref_cons_inv htop
    · rw [getStor_eq_of_state_eq hstate ca, getBal_eq_of_state_eq hstate ca]
      exact hc.2 (by rw [hx]; exact hw)
    · have : s3.getCode ca = s1.getCode ca := by
        unfold Devm.getCode Devm.getAcct; rw [hstate]
      rw [this]; exact h.code
    · have : s3.getBal = s1.getBal := funext (getBal_eq_of_state_eq hstate)
      rw [this]; exact h.side
  | last hrun =>
    rename_i s1 l r2
    intro xs h
    have hc := h.claim
    cases l with
    | selfdestruct => simp [walk] at hc
    | revert =>
      exfalso
      simp only [Linst.Run, Linst.run] at hrun
      rcases Except.bind_eq_ok hrun with ⟨v1, h1, h2⟩
      rcases Except.bind_eq_ok h2 with ⟨v2, h3, h4⟩
      rcases Except.bind_eq_ok h4 with ⟨v3, h5, h6⟩
      contradiction
    | stop =>
      have hf := Linst.run_instructionFrame e s1 .stop (by simp)
      rw [show Linst.run e s1 .stop = .ok r2 from hrun] at hf
      exact ⟨by rw [← show s1.getBal = r2.getBal from funext hf.getBal]; exact h.side,
        by
          show c.Inv (Devm.getStor r2 ca) 0 (r2.getBal ca)
          rw [← show Devm.getStor s1 ca = Devm.getStor r2 ca from hf.getStor ca,
            ← show s1.getBal ca = r2.getBal ca from hf.getBal ca]
          exact hc⟩
    | return_ =>
      have hf := Linst.run_instructionFrame e s1 .return_ (by simp)
      rw [show Linst.run e s1 .return_ = .ok r2 from hrun] at hf
      exact ⟨by rw [← show s1.getBal = r2.getBal from funext hf.getBal]; exact h.side,
        by
          show c.Inv (Devm.getStor r2 ca) 0 (r2.getBal ca)
          rw [← show Devm.getStor s1 ca = Devm.getStor r2 ca from hf.getStor ca,
            ← show s1.getBal ca = r2.getBal ca from hf.getBal ca]
          exact hc⟩
  | next hi _ ihr =>
    intro xs h
    rcases ask_sound hs hfork ht ih hi ⟨h.top, h.claim, h.code, h.side⟩ with ⟨ys, hys⟩
    exact ihr hys
  | call hget burn _ ihr =>
    rename_i s1 s2 k f r2 _
    intro xs h
    have hstate : s2.state = s1.state := burn.state.symm
    refine ihr (xs := xs) ⟨by rw [← burn.stack]; exact h.top, ?_, ?_, ?_⟩
    · rw [getStor_eq_of_state_eq hstate ca, getBal_eq_of_state_eq hstate ca]
      exact hΓ k f hget _ _ _ h.claim
    · have : s2.getCode ca = s1.getCode ca := by
        unfold Devm.getCode Devm.getAcct; rw [hstate]
      rw [this]; exact h.code
    · have : s2.getBal = s1.getBal := funext (getBal_eq_of_state_eq hstate)
      rw [this]; exact h.side

end Creance
