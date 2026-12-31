import Jaune.Types
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-!
# The rules

The whole coin on one page, with no machine code in sight. `Creance/Proof.lean`
ties the deployed code to these rules.
-/

namespace Creance

open Jaune

/-- What the coin remembers. A keeper of 0 means nobody. -/
structure Book where
  coins : Adr → ℕ
  keeper : Adr → ℕ
  limit : Adr → ℕ
  day : Adr → ℕ
  spent : Adr → ℕ
  turn : Adr → ℕ

/-- The keeper's turns are counted up to the largest number a word can hold. -/
def lastTurn : ℕ := 2 ^ 256 - 1

def bump (n : ℕ) : ℕ := if n = lastTurn then n else n + 1

namespace Book

/-- `x` coins arrive. -/
def give (β : Book) (a : Adr) (x : ℕ) : Book :=
  { β with coins := Function.update β.coins a (β.coins a + x) }

/-- `x` coins leave. -/
def take (β : Book) (a : Adr) (x : ℕ) : Book :=
  { β with coins := Function.update β.coins a (β.coins a - x) }

/-- What this account has paid out by the time it pays on `today`. -/
def soFar (β : Book) (a : Adr) (today : ℕ) : ℕ := if β.day a < today then 0 else β.spent a

/-- An account on a line writes down what it pays. Other accounts don't. -/
def note (β : Book) (a : Adr) (x today : ℕ) : Book :=
  if β.keeper a = 0 then β else
    { β with
      day := Function.update β.day a (max (β.day a) today)
      spent := Function.update β.spent a (β.soFar a today + x) }

/-- The line lets this payment through. -/
def Lets (β : Book) (a : Adr) (x today : ℕ) : Prop :=
  β.keeper a ≠ 0 → β.soFar a today + x ≤ β.limit a

/-- The keeper sets the line, and the day starts again. -/
def set (β : Book) (a : Adr) (k : Adr) (limit today : ℕ) : Book :=
  { β with
    keeper := Function.update β.keeper a k.toNat
    limit := Function.update β.limit a limit
    day := Function.update β.day a today
    spent := Function.update β.spent a 0
    turn := Function.update β.turn a (bump (β.turn a)) }

end Book

/-- Everything that can happen. -/
inductive Act
  /-- Ether comes in and `x` coins go to `a`. -/
  | deposit (a : Adr) (x : ℕ)
  /-- `a` pays `b`. -/
  | pay (a b : Adr) (x today : ℕ)
  /-- `a` turns coins back into ether. -/
  | cash (a : Adr) (x today : ℕ)
  /-- `a` goes on `k`'s line. -/
  | tie (a k : Adr) (limit today : ℕ)
  /-- `k` moves `a`'s line. -/
  | line (a k : Adr) (limit today : ℕ)
  /-- `k` sets `a`'s line to 0 and takes everything back. -/
  | callBack (a k : Adr) (today : ℕ)

open Book in
/-- When each thing may happen, and what the book says after. -/
inductive Step : Book → Act → Book → Prop
  | deposit {β a x} : Step β (.deposit a x) (β.give a x)
  | pay {β a b x t} : x ≤ β.coins a → β.Lets a x t →
      Step β (.pay a b x t) (((β.note a x t).take a x).give b x)
  | cash {β a x t} : x ≤ β.coins a → β.Lets a x t →
      Step β (.cash a x t) ((β.note a x t).take a x)
  | tie {β a k l t} : β.keeper a = 0 → Step β (.tie a k l t) (β.set a k l t)
  | line {β a k l t} : β.keeper a ≠ 0 → β.keeper a = k.toNat →
      Step β (.line a k l t) (β.set a k l t)
  | callBack {β a k t} : β.keeper a ≠ 0 → β.keeper a = k.toNat →
      Step β (.callBack a k t) (((β.set a k 0 t).take a (β.coins a)).give k (β.coins a))

/-- A history: what the book was, what happened, what the book is. -/
inductive History : Book → List Act → Book → Prop
  | start {β} : History β [] β
  | next {β β₁ β₂ acts act} : History β acts β₁ → Step β₁ act β₂ →
      History β (acts ++ [act]) β₂

/-- What `a` paid or cashed out, by its own say. What its keeper calls back isn't counted. -/
def Act.paidBy (a : Adr) : Act → ℕ
  | .pay b _ x _ => if b = a then x else 0
  | .cash b x _ => if b = a then x else 0
  | _ => 0

def paidBy (a : Adr) (acts : List Act) : ℕ := (acts.map (Act.paidBy a)).sum

/-- The keeper left `a` alone. -/
def Act.leaves (a : Adr) : Act → Prop
  | .tie b _ _ _ => b ≠ a
  | .line b _ _ _ => b ≠ a
  | .callBack b _ _ => b ≠ a
  | _ => True

/-- Nobody has paid out more than their limit. -/
def Book.Fair (β : Book) : Prop := ∀ a, β.spent a ≤ β.limit a

theorem Step.fair {β β' : Book} {act} (h : Step β act β') (hf : β.Fair) : β'.Fair := by
  intro a
  have := hf a
  cases h with
  | deposit => exact this
  | @pay b c x t _ hl =>
    by_cases hk : β.keeper b = 0
    · simpa [Book.give, Book.take, Book.note, hk] using this
    · have := hl hk
      by_cases hab : a = b
      · subst hab; simpa [Book.give, Book.take, Book.note, hk] using this
      · simpa [Book.give, Book.take, Book.note, hk, Function.update_of_ne hab] using hf a
  | @cash b x t _ hl =>
    by_cases hk : β.keeper b = 0
    · simpa [Book.take, Book.note, hk] using this
    · have := hl hk
      by_cases hab : a = b
      · subst hab; simpa [Book.take, Book.note, hk] using this
      · simpa [Book.take, Book.note, hk, Function.update_of_ne hab] using hf a
  | @tie b k l t _ =>
    by_cases hab : a = b
    · subst hab; simp [Book.set]
    · simpa [Book.set, Function.update_of_ne hab] using hf a
  | @line b k l t _ _ =>
    by_cases hab : a = b
    · subst hab; simp [Book.set]
    · simpa [Book.set, Function.update_of_ne hab] using hf a
  | @callBack b k t _ _ =>
    by_cases hab : a = b
    · subst hab; simp [Book.set, Book.give, Book.take]
    · simpa [Book.set, Book.give, Book.take, Function.update_of_ne hab] using hf a

theorem History.fair {β β' : Book} {acts} (h : History β acts β') (hf : β.Fair) : β'.Fair := by
  induction h with
  | start => exact hf
  | next _ s ih => exact s.fair ih

/-- One step of the line law. -/
theorem Step.lineLaw {β β' : Book} {act} {a : Adr} (h : Step β act β') (hf : β.Fair)
    (hl : act.leaves a) (hk : β.keeper a ≠ 0) :
    β'.keeper a = β.keeper a ∧ β'.limit a = β.limit a ∧ β.day a ≤ β'.day a ∧
      β.spent a + act.paidBy a ≤ β'.spent a + β.limit a * (β'.day a - β.day a) := by
  have key : ∀ x t, β.Lets a x t →
      (β.note a x t).keeper a = β.keeper a ∧ (β.note a x t).limit a = β.limit a ∧
      β.day a ≤ (β.note a x t).day a ∧
      β.spent a + x ≤ (β.note a x t).spent a +
        β.limit a * ((β.note a x t).day a - β.day a) := by
    intro x t hlets
    simp only [Book.note, hk, ite_false, Function.update_self, Book.soFar]
    refine ⟨trivial, trivial, le_max_left _ _, ?_⟩
    by_cases hd : β.day a < t
    · have h1 : max (β.day a) t - β.day a = t - β.day a := by
        rw [max_eq_right (le_of_lt hd)]
      have h2 : β.limit a * 1 ≤ β.limit a * (t - β.day a) :=
        Nat.mul_le_mul_left _ (by omega)
      have := hf a
      rw [h1, ite_eq_left hd]
      omega
    · rw [ite_eq_right hd]
      omega
  have other : ∀ b x t, a ≠ b →
      (β.note b x t).keeper a = β.keeper a ∧ (β.note b x t).limit a = β.limit a ∧
      (β.note b x t).day a = β.day a ∧ (β.note b x t).spent a = β.spent a := by
    intro b x t hab
    unfold Book.note
    split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · simp [Function.update_of_ne hab]
  cases h with
  | deposit => simp [Act.paidBy, Book.give]
  | @pay b c x t _ hlets =>
    by_cases hab : b = a
    · subst hab
      simpa [Act.paidBy, Book.give, Book.take] using key x t hlets
    · obtain ⟨h1, h2, h3, h4⟩ := other b x t (Ne.symm hab)
      simp only [Act.paidBy, Book.give, Book.take, ite_eq_right hab, h1, h2, h3, h4]
      simp
  | @cash b x t _ hlets =>
    by_cases hab : b = a
    · subst hab
      simpa [Act.paidBy, Book.take] using key x t hlets
    · obtain ⟨h1, h2, h3, h4⟩ := other b x t (Ne.symm hab)
      simp only [Act.paidBy, Book.take, ite_eq_right hab, h1, h2, h3, h4]
      simp
  | @tie b k l t _ =>
    have hab : a ≠ b := Ne.symm hl
    simp [Act.paidBy, Book.set, Function.update_of_ne hab]
  | @line b k l t _ _ =>
    have hab : a ≠ b := Ne.symm hl
    simp [Act.paidBy, Book.set, Function.update_of_ne hab]
  | @callBack b k t _ _ =>
    have hab : a ≠ b := Ne.symm hl
    simp [Act.paidBy, Book.set, Book.give, Book.take, Function.update_of_ne hab]

theorem paidBy_append (a : Adr) (acts : List Act) (act : Act) :
    paidBy a (acts ++ [act]) = paidBy a acts + act.paidBy a := by
  simp [paidBy]

/-- **The line holds.** While its keeper leaves it alone, an agent pays out at
most its limit for each day, whoever asks, however often, over any history. -/
theorem History.lineHolds {β β' : Book} {acts} {a : Adr} (h : History β acts β')
    (hf : β.Fair) (hk : β.keeper a ≠ 0) (hl : ∀ act ∈ acts, act.leaves a) :
    β'.keeper a = β.keeper a ∧ β'.limit a = β.limit a ∧ β.day a ≤ β'.day a ∧
      paidBy a acts ≤ β.limit a * (β'.day a - β.day a + 1) := by
  suffices H : β'.keeper a = β.keeper a ∧ β'.limit a = β.limit a ∧ β.day a ≤ β'.day a ∧
      β.spent a + paidBy a acts ≤ β'.spent a + β.limit a * (β'.day a - β.day a) by
    obtain ⟨h1, h2, h3, h4⟩ := H
    have h5 := h.fair hf a
    rw [h2] at h5
    refine ⟨h1, h2, h3, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega
  induction h with
  | start => simp [paidBy]
  | @next β₁ β₂ acts act hh s ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun act ha => hl act (by simp [ha]))
    obtain ⟨g1, g2, g3, g4⟩ := s.lineLaw (a := a) (hh.fair hf) (hl act (by simp)) (by rw [h1]; exact hk)
    refine ⟨g1.trans h1, g2.trans h2, h3.trans g3, ?_⟩
    rw [paidBy_append]
    rw [h2] at g4
    have h6 : β.limit a * (β₂.day a - β.day a) =
        β.limit a * (β₂.day a - β₁.day a) + β.limit a * (β₁.day a - β.day a) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega

/-- **A cut line stays cut.** With the limit at 0, an agent pays out nothing,
even coins it is sent later. -/
theorem History.cutLine {β β' : Book} {acts} {a : Adr} (h : History β acts β')
    (hf : β.Fair) (hk : β.keeper a ≠ 0) (h0 : β.limit a = 0)
    (hl : ∀ act ∈ acts, act.leaves a) : paidBy a acts = 0 := by
  have := (h.lineHolds hf hk hl).2.2.2
  rw [h0, Nat.zero_mul] at this
  omega

/-- **One keeper, for good.** Once an account has a keeper, it keeps that one. -/
theorem History.keeperStays {β β' : Book} {acts} {a : Adr} (h : History β acts β')
    (hk : β.keeper a ≠ 0) : β'.keeper a = β.keeper a := by
  induction h with
  | start => rfl
  | @next β₁ β₂ acts act _ s ih =>
    rw [← ih]
    rw [← ih] at hk
    have note : ∀ b x t, (β₁.note b x t).keeper = β₁.keeper := by
      intro b x t; unfold Book.note; split <;> rfl
    cases s with
    | deposit => rfl
    | pay => simp [Book.give, Book.take, note]
    | cash => simp [Book.take, note]
    | @tie b k l t hz =>
      have : a ≠ b := by rintro rfl; exact hk hz
      simp [Book.set, Function.update_of_ne this]
    | @line b k l t _ he =>
      by_cases hab : a = b
      · subst hab; simp [Book.set, he]
      · simp [Book.set, Function.update_of_ne hab]
    | @callBack b k t _ he =>
      by_cases hab : a = b
      · subst hab; simp [Book.set, Book.give, Book.take, he]
      · simp [Book.set, Book.give, Book.take, Function.update_of_ne hab]

/-! ## What a keeper can see

Every change to a line adds one to the account's turn count. So if the count
hasn't moved, the keeper left the account alone. -/

theorem Book.note_coins {β : Book} {a : Adr} {x t : ℕ} : (β.note a x t).coins = β.coins := by
  unfold Book.note; split <;> rfl

theorem Book.note_turn {β : Book} {a : Adr} {x t : ℕ} : (β.note a x t).turn = β.turn := by
  unfold Book.note; split <;> rfl

theorem le_bump (n : ℕ) : n ≤ bump n := by unfold bump; split <;> omega

theorem Step.turn {β β' : Book} {act : Act} (s : Step β act β') (a : Adr) :
    (act.leaves a ∧ β'.turn a = β.turn a) ∨ β'.turn a = bump (β.turn a) := by
  have set : ∀ (b k : Adr) (l t : ℕ), (b ≠ a ∧ (β.set b k l t).turn a = β.turn a) ∨
      (β.set b k l t).turn a = bump (β.turn a) := by
    intro b k l t
    by_cases h : a = b
    · subst h; right; simp [Book.set]
    · left; exact ⟨Ne.symm h, by simp [Book.set, Function.update_of_ne h]⟩
  cases s with
  | deposit => exact .inl ⟨trivial, rfl⟩
  | pay => exact .inl ⟨trivial, by simp [Book.give, Book.take, Book.note_turn]⟩
  | cash => exact .inl ⟨trivial, by simp [Book.take, Book.note_turn]⟩
  | @tie b k l t _ => exact set b k l t
  | @line b k l t _ _ => exact set b k l t
  | @callBack b k t _ _ => exact set b k 0 t

theorem History.turn_le {β β' : Book} {acts : List Act} (h : History β acts β') (a : Adr) :
    β.turn a ≤ β'.turn a := by
  induction h with
  | start => exact le_rfl
  | next _ s ih =>
    rcases s.turn a with ⟨_, h⟩ | h
    · rw [h]; exact ih
    · rw [h]; exact ih.trans (le_bump _)

theorem History.untouched {β β' : Book} {acts : List Act} (h : History β acts β') (a : Adr)
    (same : β'.turn a = β.turn a) (room : β.turn a ≠ lastTurn) : ∀ act ∈ acts, act.leaves a := by
  induction h with
  | start => simp
  | @next β₁ β₂ acts act hh s ih =>
    have h1 := hh.turn_le a
    rcases s.turn a with ⟨hl, h⟩ | h
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih (h.symm.trans same) x hx
      · rw [List.mem_singleton.mp hx]; exact hl
    · exfalso
      unfold bump at h
      split at h
      · exact room (by omega)
      · omega

theorem Step.coins {β β' : Book} {act : Act} (s : Step β act β') {a : Adr} (hl : act.leaves a) :
    β.coins a ≤ β'.coins a + act.paidBy a := by
  have take : ∀ (β : Book) (b : Adr) (x : ℕ), b ≠ a → (β.take b x).coins a = β.coins a :=
    fun β b x h => by simp [Book.take, Function.update_of_ne (Ne.symm h)]
  have give : ∀ (β : Book) (b : Adr) (x : ℕ), β.coins a ≤ (β.give b x).coins a := by
    intro β b x
    by_cases h : a = b
    · subst h; simp [Book.give]
    · simp [Book.give, Function.update_of_ne h]
  have out : ∀ (b : Adr) (x t : ℕ),
      β.coins a ≤ ((β.note b x t).take b x).coins a + if b = a then x else 0 := by
    intro b x t
    by_cases h : b = a
    · have h1 : ((β.note b x t).take b x).coins a = β.coins a - x := by
        rw [h]; simp [Book.take, Book.note_coins]
      have h2 : (if b = a then x else 0) = x := by simp [h]
      rw [h1, h2]; omega
    · rw [take _ _ _ h, Book.note_coins]; exact Nat.le_add_right _ _
  cases s with
  | deposit => exact (give _ _ _).trans (Nat.le_add_right _ _)
  | @pay b c x t _ _ => exact (out b x t).trans (Nat.add_le_add_right (give _ _ _) _)
  | @cash b x t _ _ => exact out b x t
  | tie => exact Nat.le_add_right _ _
  | line => exact Nat.le_add_right _ _
  | @callBack b k t _ _ =>
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine le_trans ?_ (give _ _ _)
    rw [take _ _ _ hl]; exact le_rfl

theorem History.coins {β β' : Book} {acts : List Act} {a : Adr} (h : History β acts β')
    (hl : ∀ act ∈ acts, act.leaves a) : β.coins a ≤ β'.coins a + paidBy a acts := by
  induction h with
  | start => exact Nat.le_add_right _ _
  | @next β₁ β₂ acts act hh s ih =>
    have h1 := ih fun x hx => hl x (List.mem_append.mpr (.inl hx))
    have h2 := s.coins (hl act (List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))))
    rw [paidBy_append]; omega

/-- **What leaves is within the line.** If an agent's turn count hasn't moved, its
coins have gone down by at most its limit for each day. -/
theorem History.seen {β β' : Book} {acts : List Act} {a : Adr} (h : History β acts β')
    (hf : β.Fair) (hk : β.keeper a ≠ 0) (same : β'.turn a = β.turn a)
    (room : β.turn a ≠ lastTurn) :
    β.coins a ≤ β'.coins a + β.limit a * (β'.day a - β.day a + 1) := by
  have hl := h.untouched a same room
  exact (h.coins hl).trans (Nat.add_le_add_left (h.lineHolds hf hk hl).2.2.2 _)

end Creance
