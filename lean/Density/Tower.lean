import Mathlib.GroupTheory.Sylow
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Analysis.Real.Sqrt

open NumberField Module
open scoped NumberField
namespace Density

theorem binary_chain {G : Type*} [Group G] [Finite G] (r : ℕ)
    (hd : 2 ^ r ∣ Nat.card G) :
    ∃ H : ℕ → Subgroup G, H 0 = ⊥ ∧
      (∀ j ≤ r, Nat.card (H j) = 2 ^ j) ∧ (∀ j < r, H j ≤ H (j+1)) := by
  induction r with
  | zero =>
    refine ⟨fun _ => ⊥, rfl, ?_, fun _ _ => le_rfl⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    simp
  | succ r ih =>
    obtain ⟨H, h0, hc, hm⟩ := ih ((pow_dvd_pow 2 (Nat.le_succ r)).trans hd)
    obtain ⟨K, hk, hle⟩ := Sylow.exists_subgroup_card_pow_succ hd (hc r le_rfl)
    refine ⟨fun j => if j ≤ r then H j else K, by simp [h0], ?_, ?_⟩
    · intro j hj
      dsimp
      split
      · exact hc _ ‹_›
      · obtain rfl : j = r + 1 := by omega
        exact hk
    · intro j hj
      by_cases h : j < r
      · simpa only [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)] using hm j h
      · obtain rfl : j = r := by omega
        simpa using hle

/-- Index j counts down from the top, so E₀ here is the paper's Eᵣ. -/
theorem last_steps (k E : Type*) [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E] (r : ℕ) (hd : 2 ^ r ∣ finrank k E) :
    ∃ L : ℕ → IntermediateField k E, L 0 = ⊤ ∧
      (∀ j ≤ r, finrank (L j) E = 2 ^ j) ∧ (∀ j < r, L (j+1) ≤ L j) := by
  rw [← IsGalois.card_aut_eq_finrank] at hd
  obtain ⟨H, h0, hc, hm⟩ := binary_chain r hd
  refine ⟨fun j => IntermediateField.fixedField (H j), by simp [h0], ?_,
    fun j hj => IntermediateField.fixedField_le (hm j hj)⟩
  intro j hj
  exact (IntermediateField.finrank_fixedField_eq_card (H j)).trans (hc j hj)

variable (k E : Type) [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]

theorem discr_unramified (hu : differentIdeal (𝓞 k) (𝓞 E) = ⊤) :
    (discr E).natAbs = (discr k).natAbs ^ finrank k E := by
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow k (𝓞 k) E (𝓞 E),
    hu, Ideal.absNorm_top, one_mul]

def primeIdealOf (K : Type) [Field K] [NumberField K] (p : ℕ) : Ideal (𝓞 K) :=
  Ideal.span {(p : 𝓞 K)}

def MarkedSplit (p : ℕ) : Prop :=
  ∀ Q : Ideal (𝓞 E), Q.IsMaximal → Q.LiesOver (primeIdealOf k p) →
    Q.ramificationIdx (𝓞 k) = 1 ∧
    Q.inertiaDeg (𝓞 k) = 1

/-- Precisely the finite-stage consequence needed from the real tower criterion.
Ramification at the rational primes of T is expressed by discriminant divisibility. -/
def RealTowerInput : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K],
    finrank ℚ K = 2 → ∀ S T : Finset ℕ, Disjoint S T →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf K p).IsPrime) →
    (∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ∣ (discr K).natAbs) →
    4 + 2 * Real.sqrt (3 + (S.card : ℝ)) < T.card →
    ∀ m : ℕ, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      IsTotallyReal L ∧ IsGalois K L ∧
      (∃ e : ℕ, m ≤ e ∧ finrank K L = 2 ^ e) ∧
      differentIdeal (𝓞 K) (𝓞 L) = ⊤ ∧ ∀ p ∈ S, MarkedSplit K L p

end Density
