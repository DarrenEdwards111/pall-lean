import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Late address queries sharing one saved configuration

In a class of payloads with the same visible information, take the payload
that arrives last. Every true query it can answer locally fixes a common bit
throughout the class. The other query coordinates therefore encode the
entire class.
-/

namespace SignedLateChoiceCacheBudget

variable {m : ℕ}

/-- Addresses at which the selected true query has no short accepting continuation. -/
noncomputable def deepAddresses
    (short : (Fin m → Bool) → Fin m → Bool → Prop) (x : Fin m → Bool) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => ¬ short x i (x i)

@[simp] theorem mem_deepAddresses (short : (Fin m → Bool) → Fin m → Bool → Prop)
    (x : Fin m → Bool) (i : Fin m) :
    i ∈ deepAddresses short x ↔ ¬ short x i (x i) := by
  classical
  simp [deepAddresses]

/-- A latest arrival in the fiber has enough distinct deep addresses to encode
all payloads in that fiber. The arrival time does not count as saved information. -/
theorem fiber_le_deep_capacity {View : Type*} (view : (Fin m → Bool) → View)
    (arrival : (Fin m → Bool) → ℕ) (short : (Fin m → Bool) → Fin m → Bool → Prop)
    (locality : ∀ x y i p, view x = view y → arrival x ≤ arrival y → short y i p → x i = p)
    (family : Finset (Fin m → Bool)) (y : Fin m → Bool)
    (same : ∀ x ∈ family, view x = view y)
    (latest : ∀ x ∈ family, arrival x ≤ arrival y) :
    family.card ≤ 2 ^ (deepAddresses short y).card := by
  classical
  let readBits (x : family) (i : deepAddresses short y) := x.val i.val
  have inj : Function.Injective readBits := by
    intro x z eqv
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ deepAddresses short y
    · exact congrFun eqv ⟨i, hi⟩
    · have quick : short y i (y i) := by simpa using hi
      exact (locality x y i (y i) (same x x.property) (latest x x.property) quick).trans
        (locality z y i (y i) (same z z.property) (latest z z.property) quick).symm
  simpa only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_bool,
    Fintype.card_coe] using Fintype.card_le_of_injective readBits inj

/-- With at most b saved bits, one payload has at least m − b different
addresses whose true signed queries have no short accepting continuation. -/
theorem many_addresses {b : ℕ} {View : Type*} [Fintype View]
    (view : (Fin m → Bool) → View) (arrival : (Fin m → Bool) → ℕ)
    (short : (Fin m → Bool) → Fin m → Bool → Prop)
    (capacity : Fintype.card View ≤ 2 ^ b)
    (locality : ∀ x y i p, view x = view y → arrival x ≤ arrival y → short y i p → x i = p) :
    ∃ y, m - b ≤ (deepAddresses short y).card := by
  classical
  by_cases fits : b ≤ m
  · letI : Nonempty View := ⟨view fun _ => false⟩
    have all : (Finset.univ : Finset View).card * 2 ^ (m - b) ≤
        (Finset.univ : Finset (Fin m → Bool)).card := by
      simp only [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_bool,
        Fintype.card_fin]
      calc
        _ ≤ 2 ^ b * 2 ^ (m - b) := Nat.mul_le_mul_right _ capacity
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le fits]
    obtain ⟨v, _, size⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (fun (x : Fin m → Bool) (_ : x ∈ Finset.univ) => Finset.mem_univ (view x))
      Finset.univ_nonempty all
    let family := Finset.univ.filter fun x : Fin m → Bool => view x = v
    change 2 ^ (m - b) ≤ family.card at size
    have populated : family.Nonempty := Finset.card_pos.mp ((Nat.two_pow_pos _).trans_le size)
    obtain ⟨y, hy, latest⟩ := family.exists_max_image arrival populated
    have bound := fiber_le_deep_capacity view arrival short locality family y
      (fun x hx => (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) latest
    exact ⟨y, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (size.trans bound)⟩
  · exact ⟨fun _ => false, by simp [Nat.sub_eq_zero_of_le (by omega : m ≤ b)]⟩

/-- On a single payload, at least m − b coordinates have a conflicting
payload with the same saved information and an earlier or equal arrival. -/
theorem many_ambiguous {b : ℕ} {View : Type*} [Fintype View]
    (view : (Fin m → Bool) → View) (arrival : (Fin m → Bool) → ℕ)
    (capacity : Fintype.card View ≤ 2 ^ b) :
    ∃ (y : Fin m → Bool) (A : Finset (Fin m)), m - b ≤ A.card ∧
      ∀ i ∈ A, ∃ x, view x = view y ∧ arrival x ≤ arrival y ∧ x i ≠ y i := by
  classical
  let fixed (y : Fin m → Bool) (i : Fin m) (p : Bool) :=
    ∀ x, view x = view y → arrival x ≤ arrival y → x i = p
  obtain ⟨y, bound⟩ := many_addresses view arrival fixed capacity
    (fun x _ _ _ same earlier agreed => agreed x same earlier)
  refine ⟨y, deepAddresses fixed y, bound, ?_⟩
  intro i hi
  simpa [fixed] using (mem_deepAddresses fixed y i).mp hi

/-- Save the first b payload bits. -/
def prefixView {b : ℕ} (fits : b ≤ m) (x : Fin m → Bool) (i : Fin b) : Bool :=
  x ⟨i.val, i.isLt.trans_le fits⟩

/-- Consult only the saved bits. An unrepresented address requires another read. -/
def prefixAnswer {b : ℕ} (saved : Fin b → Bool) (i : Fin m) : Option Bool :=
  if h : i.val < b then some (saved ⟨i.val, h⟩) else none

theorem prefixAnswer_spec {b : ℕ} (fits : b ≤ m) (x : Fin m → Bool) (i : Fin m) (p : Bool) :
    prefixAnswer (prefixView fits x) i = some p ↔ i.val < b ∧ x i = p := by
  unfold prefixAnswer prefixView
  split <;> simp_all

/-- This b-bit summary answers all the queries about the first b coordinates.
Exactly m − b addresses remain for every payload, attaining the counting bound. -/
theorem prefix_cache_exact {b : ℕ} (fits : b ≤ m) (x : Fin m → Bool) :
    (deepAddresses (fun z i p => prefixAnswer (prefixView fits z) i = some p) x).card = m - b := by
  classical
  have e : deepAddresses (fun z i p => prefixAnswer (prefixView fits z) i = some p) x =
      Finset.univ \ (Finset.univ.filter fun i : Fin m => i.val < b) := by
    ext i
    simp [prefixAnswer_spec]
  rw [e, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Fin.card_filter_val_lt, Nat.min_eq_right fits]

end SignedLateChoiceCacheBudget

#print axioms SignedLateChoiceCacheBudget.many_addresses
#print axioms SignedLateChoiceCacheBudget.many_ambiguous
#print axioms SignedLateChoiceCacheBudget.prefix_cache_exact
