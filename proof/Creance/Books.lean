import Blanc.BalanceAlgebra
import Blanc.CommonProofs
import Blanc.LadderBase
import Creance.Coin
import Creance.Rules

/-!
# From storage to book

`book σ` reads the contract's storage as a `Book`. These lemmas say what each
write to storage does to it, and that no two entries share a place.
-/

namespace Creance

open Blanc Jaune

/-- Where a fact about `a` is kept. -/
def at_ (f : Fact) (a : Adr) : B256 := f.word ||| a.toB256

/-- Where a hashed entry is kept. -/
def hashed (tag h : B256) : B256 := tag ||| (low254 &&& h)

def book (σ : Stor) : Book where
  coins a := (σ.get a.toB256).toNat
  keeper a := (σ.get (at_ .keeper a)).toNat
  limit a := (σ.get (at_ .limit a)).toNat
  day a := (σ.get (at_ .day a)).toNat
  spent a := (σ.get (at_ .spent a)).toNat
  turn a := (σ.get (at_ .turn a)).toNat

/-! ## No two entries share a place -/

theorem or_split {k n m : ℕ} (h : m < 2 ^ n) : 2 ^ n * k ||| m = 2 ^ n * k + m :=
  (Nat.two_pow_add_eq_or_of_lt h k).symm

theorem tag_or (f : Fact) (a : Adr) :
    ((at_ f a).1.2).toNat = f.tag.toNat + a.1.toNat := by
  have h1 : (at_ f a).1.2 = f.tag ||| a.1.toUInt64 := rfl
  have h2 : a.1.toNat < 2 ^ 32 := UInt32.toNat_lt a.1
  rw [h1, UInt64.toNat_or, UInt32.toNat_toUInt64]
  have h3 : ∃ k, f.tag.toNat = 2 ^ 32 * k := by
    cases f
    exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  rcases h3 with ⟨k, hk⟩
  rw [hk, or_split h2]

theorem tag_ge (f : Fact) : 2 ^ 32 ≤ f.tag.toNat := by cases f <;> decide

theorem at_ne_adr (f : Fact) (a b : Adr) : at_ f a ≠ b.toB256 := by
  intro h
  have h1 := tag_or f a
  rw [h] at h1
  have h2 : (b.toB256).1.2.toNat = b.1.toNat := by
    show b.1.toUInt64.toNat = _
    exact UInt32.toNat_toUInt64 b.1
  have h3 := UInt32.toNat_lt b.1
  have h4 := tag_ge f
  omega

theorem at_inj {f g : Fact} {a b : Adr} : at_ f a = at_ g b ↔ f = g ∧ a = b := by
  constructor
  · intro h
    have h1 := tag_or f a
    have h2 := tag_or g b
    rw [h] at h1
    have h3 := UInt32.toNat_lt a.1
    have h4 := UInt32.toNat_lt b.1
    have hfg : f = g := by
      cases f <;> cases g <;> first | rfl | (exfalso; simp [Fact.tag] at h1 h2; omega)
    subst hfg
    refine ⟨rfl, Prod.ext (UInt32.toNat_inj.mp (by omega)) ?_⟩
    have h5 : (at_ f a).2 = (at_ f b).2 := by rw [h]
    have h6 : ∀ c : Adr, (at_ f c).2 = c.2 := by
      intro c
      show (0 : B128) ||| c.2 = c.2
      exact B128.zero_or
    rwa [h6, h6] at h5
  · rintro ⟨rfl, rfl⟩; rfl

theorem hashed_top {tag h : B256} : tag.1.1.toNat ≤ (hashed tag h).1.1.toNat := by
  have h1 : (hashed tag h).1.1 = tag.1.1 ||| ((low254 &&& h).1.1) := rfl
  rw [h1, UInt64.toNat_or]
  exact Nat.left_le_or

/-- Both hash tags sit in the top word, which addresses and facts leave empty. -/
def Tagged (tag : B256) : Prop := 0 < tag.1.1.toNat

theorem used_tagged : Tagged usedTag := by unfold Tagged; decide
theorem allowance_tagged : Tagged allowanceTag := by unfold Tagged; decide

theorem hashed_ne_adr {tag h : B256} (ht : Tagged tag) (a : Adr) : hashed tag h ≠ a.toB256 := by
  intro hh
  have h1 := hashed_top (tag := tag) (h := h)
  rw [hh] at h1
  have h2 : (a.toB256).1.1.toNat = 0 := rfl
  unfold Tagged at ht
  omega

theorem hashed_ne_at {tag h : B256} (ht : Tagged tag) (f : Fact) (a : Adr) :
    hashed tag h ≠ at_ f a := by
  intro hh
  have h1 := hashed_top (tag := tag) (h := h)
  rw [hh] at h1
  have h2 : (at_ f a).1.1.toNat = 0 := by
    have : (at_ f a).1.1 = (0 : UInt64) ||| 0 := by cases f <;> rfl
    rw [this]; rfl
  unfold Tagged at ht
  omega

/-! ## What a write does to the book -/

theorem get_set (σ : Stor) (k v q : B256) : (σ.set k v).get q = if k = q then v else σ.get q := by
  by_cases h : k = q
  · subst h; rw [Stor.get_set_self, ite_eq_left rfl]
  · rw [Stor.get_set_ne σ h, ite_eq_right h]

theorem book_coin (σ : Stor) (a : Adr) (v : B256) :
    book (σ.set a.toB256 v) =
      { book σ with coins := Function.update (book σ).coins a v.toNat } := by
  have h1 : ∀ f b, (σ.set a.toB256 v).get (at_ f b) = σ.get (at_ f b) := fun f b => by
    rw [get_set, ite_eq_right (Ne.symm (at_ne_adr f b a))]
  have h2 : (fun b : Adr => ((σ.set a.toB256 v).get b.toB256).toNat) =
      Function.update (book σ).coins a v.toNat := by
    funext b
    rw [get_set]
    by_cases h : a = b
    · subst h; simp
    · rw [ite_eq_right (fun hh => h (Adr.toB256_inj hh)), Function.update_of_ne (Ne.symm h)]; rfl
  simp only [book, h1]
  congr 1

theorem book_fact (σ : Stor) (f : Fact) (a : Adr) (v : B256) :
    book (σ.set (at_ f a) v) =
      { coins := (book σ).coins
        keeper := if f = .keeper then Function.update (book σ).keeper a v.toNat else (book σ).keeper
        limit := if f = .limit then Function.update (book σ).limit a v.toNat else (book σ).limit
        day := if f = .day then Function.update (book σ).day a v.toNat else (book σ).day
        spent := if f = .spent then Function.update (book σ).spent a v.toNat else (book σ).spent
        turn := if f = .turn then Function.update (book σ).turn a v.toNat else (book σ).turn } := by
  have h1 : ∀ b : Adr, (σ.set (at_ f a) v).get b.toB256 = σ.get b.toB256 := fun b => by
    rw [get_set, ite_eq_right (at_ne_adr f a b)]
  have h2 : ∀ g, (fun b : Adr => ((σ.set (at_ f a) v).get (at_ g b)).toNat) =
      if f = g then Function.update (fun b => (σ.get (at_ g b)).toNat) a v.toNat
      else (fun b => (σ.get (at_ g b)).toNat) := by
    intro g
    funext b
    rw [get_set]
    by_cases h : f = g
    · subst h
      by_cases hab : a = b
      · subst hab; simp
      · rw [ite_eq_right (fun hh => hab (at_inj.mp hh).2), ite_eq_left rfl,
          Function.update_of_ne (Ne.symm hab)]
    · rw [ite_eq_right (fun hh => h (at_inj.mp hh).1), ite_eq_right h]
  simp only [book, h1, h2]

theorem book_hashed (σ : Stor) {tag h : B256} (ht : Tagged tag) (v : B256) :
    book (σ.set (hashed tag h) v) = book σ := by
  have h1 : ∀ b : Adr, (σ.set (hashed tag h) v).get b.toB256 = σ.get b.toB256 := fun b => by
    rw [get_set, ite_eq_right (hashed_ne_adr ht b)]
  have h2 : ∀ f b, (σ.set (hashed tag h) v).get (at_ f b) = σ.get (at_ f b) := fun f b => by
    rw [get_set, ite_eq_right (hashed_ne_at ht f b)]
  simp only [book, h1, h2]

/-! ## What a write does to the sum of all balances -/

theorem sum_other (σ : Stor) {k : B256} (h : ∀ a : Adr, k ≠ a.toB256) (v : B256) :
    balSum (σ.set k v) = balSum σ := by
  have : Stor.rest (σ.set k v) = Stor.rest σ := by
    funext a
    show (σ.set k v).get a.toB256 = σ.get a.toB256
    rw [get_set, ite_eq_right (h a)]
  rw [balSum, balSum, this]

theorem sum_take (σ : Stor) (a : Adr) {x : B256} (h : x ≤ σ.get a.toB256) :
    balSum (σ.set a.toB256 (σ.get a.toB256 - x)) + x.toNat = balSum σ := by
  have hd : Decrease a x (Stor.rest σ) (Stor.rest (σ.set a.toB256 (σ.get a.toB256 - x))) := by
    intro b
    constructor
    · rintro rfl
      show σ.get a.toB256 - x = (σ.set _ _).get a.toB256
      rw [Stor.get_set_self]
    · intro hne
      show σ.get b.toB256 = (σ.set _ _).get b.toB256
      rw [get_set, ite_eq_right (fun hh => hne (Adr.toB256_inj hh))]
  have h1 := sum_sub_assoc hd h
  have h2 : (σ.get a.toB256).toNat ≤ sum (Stor.rest σ) := le_sum (f := Stor.rest σ) (k := a)
  have h3 := B256.toNat_le_toNat h
  simp only [balSum]
  omega

theorem sum_give (σ : Stor) (a : Adr) (x : B256) :
    balSum (σ.set a.toB256 (x + σ.get a.toB256)) ≤ balSum σ + x.toNat := by
  apply sum_increase_le (k := a)
  intro b
  constructor
  · rintro rfl
    show σ.get a.toB256 + x = (σ.set _ _).get a.toB256
    rw [Stor.get_set_self, B256.add_comm]
  · intro hne
    show σ.get b.toB256 = (σ.set _ _).get b.toB256
    rw [get_set, ite_eq_right (fun hh => hne (Adr.toB256_inj hh))]

theorem coin_le_sum (σ : Stor) (a : Adr) : (σ.get a.toB256).toNat ≤ balSum σ :=
  le_sum (f := Stor.rest σ) (k := a)

/-! ## Addresses and flags -/

theorem toB256_eq_zero {a : Adr} : a.toB256 = 0 ↔ a = 0 :=
  ⟨fun h => Adr.toB256_inj (h.trans (by rfl)), fun h => by subst h; rfl⟩

/-- `clean` keeps the address and drops the rest. -/
theorem clean_eq (w : B256) : (~~~ addressMask) &&& w = w.toAdr.toB256 := by
  rcases w with ⟨⟨w1, w2⟩, w3⟩
  have h1 : (~~~ (UInt64.max : UInt64)) &&& w1 = 0 := by
    have : (~~~ (UInt64.max : UInt64)) = 0 := by decide
    rw [this, UInt64.zero_and]
  have h2 : (~~~ (0xffffffff00000000 : UInt64)) &&& w2 = w2.toUInt32.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
    have : (~~~ (0xffffffff00000000 : UInt64)).toNat = 2 ^ 32 - 1 := by decide
    rw [this, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
  have h3 : (~~~ (0 : B128)) &&& w3 = w3 := by
    rcases w3 with ⟨u, v⟩
    show ((~~~ (0 : UInt64)) &&& u, (~~~ (0 : UInt64)) &&& v) = (u, v)
    simp
  show (((~~~ (UInt64.max : UInt64)) &&& w1, (~~~ (0xffffffff00000000 : UInt64)) &&& w2),
    (~~~ (0 : B128)) &&& w3) = ((0, w2.toUInt32.toUInt64), w3)
  rw [h1, h2, h3]

theorem u64_or_zero {x y : UInt64} : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have h' : x.toNat ||| y.toNat = 0 := by
      rw [← UInt64.toNat_or, h]; rfl
    have h1 : x.toNat ≤ 0 := h' ▸ Nat.left_le_or
    have h2 : y.toNat ≤ 0 := h' ▸ Nat.right_le_or
    exact ⟨UInt64.toNat_inj.mp (Nat.le_zero.mp h1), UInt64.toNat_inj.mp (Nat.le_zero.mp h2)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem or_eq_zero {x y : B256} : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  rcases x with ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩
  rcases y with ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩
  constructor
  · intro h
    have h1 := congrArg (fun z : B256 => z.1.1) h
    have h2 := congrArg (fun z : B256 => z.1.2) h
    have h3 := congrArg (fun z : B256 => z.2.1) h
    have h4 := congrArg (fun z : B256 => z.2.2) h
    obtain ⟨rfl, rfl⟩ := u64_or_zero.mp h1
    obtain ⟨rfl, rfl⟩ := u64_or_zero.mp h2
    obtain ⟨rfl, rfl⟩ := u64_or_zero.mp h3
    obtain ⟨rfl, rfl⟩ := u64_or_zero.mp h4
    exact ⟨rfl, rfl⟩
  · rintro ⟨hx, hy⟩; rw [hx, hy]; rfl

theorem one_ne_zero' : (1 : B256) ≠ 0 := Ne.symm B256.zero_ne_one

theorem eqCheck_zero {x y : B256} : B256.eqCheck x y = 0 ↔ x ≠ y := by
  unfold B256.eqCheck; split <;> simp_all [one_ne_zero']
theorem ltCheck_zero {x y : B256} : B256.ltCheck x y = 0 ↔ ¬ x < y := by
  unfold B256.ltCheck; split <;> simp_all [one_ne_zero']
theorem gtCheck_zero {x y : B256} : B256.gtCheck x y = 0 ↔ ¬ y < x := by
  unfold B256.gtCheck; split <;> simp_all [one_ne_zero']

end Creance
