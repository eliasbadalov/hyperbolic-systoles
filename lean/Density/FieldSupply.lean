import Density.Base
import Density.Quadratic
import Density.Inert
import Density.Margin

open Finset Module NumberField
open scoped NumberField
namespace Density

theorem odd_discr_divisor {a i δ q : ℕ} (h : 4*a = i^2*δ)
    (ha : Squarefree a) (hq : q.Prime) (ho : 2 < q) (hd : q ∣ a) : q ∣ δ := by
  have hq₄ : ¬q ∣ 4 := by
    have hn : ¬ q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) ho
    exact hq.not_dvd_mul hn hn
  have h' : q ∣ i^2 * δ := h ▸ dvd_mul_of_dvd_right hd 4
  rcases hq.dvd_mul.mp h' with hi | hδ
  · have he : q*q ∣ 4*a := by
      rw [h, pow_two]
      exact dvd_mul_of_dvd_left (mul_dvd_mul (hq.dvd_of_dvd_pow hi) (hq.dvd_of_dvd_pow hi)) _
    have hc := (hq.coprime_iff_not_dvd.mpr hq₄)
    exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp ha q hq)
      ((hc.mul_left hc).dvd_of_dvd_mul_left he))
  · exact hδ

def SuitableBase (a : ℕ) (s : Primes.Lists a) (k : Type) [Field k] [NumberField k]
    (T : Finset ℕ) : Prop :=
  IsTotallyReal k ∧ finrank ℚ k = 2 ∧ (discr k).natAbs ≤ 2^(C*2) ∧
  Disjoint s.all T ∧
  (∀ p ∈ s.all, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime) ∧
  (∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ∣ (discr k).natAbs) ∧
  4 + 2 * Real.sqrt (3 + (s.all.card:ℝ)) < T.card

set_option exponentiation.threshold 500000 in
theorem field_supply :
    ∃ (a : ℕ) (s : Primes.Lists a) (k : Type) (_ : Field k) (_ : NumberField k)
      (T : Finset ℕ), SuitableBase a s k T := by
  obtain ⟨a,T,ha,hsq,hu,hct,hT,⟨s⟩⟩ := Primes.base_supply
  have hns : ¬IsSquare a := by
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨hpr,-,-,hd⟩ := hT q hq
    rintro ⟨z,rfl⟩
    have hdz : q ∣ z := (hpr.dvd_mul.mp hd).elim id id
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq q hpr) (mul_dvd_mul hdz hdz)
  obtain ⟨K, hfield, hnum, hreal, hk, x, hx, ht⟩ := quadratic_base hns
  obtain ⟨i, hi⟩ := quadratic_index hk x hx ht
  refine ⟨a,s,K,hfield,hnum,T,?_⟩
  have hm := s.marked
  have hcount := s.count
  unfold SuitableBase
  generalize s.all = S at hm hcount ⊢
  refine ⟨hreal,hk,?_,?_,?_,?_,?_⟩
  · have hd : (discr K).natAbs ∣ 4*a := by rw [hi]; exact dvd_mul_left _ _
    calc
      _ ≤ 4*a := Nat.le_of_dvd (by positivity) hd
      _ ≤ 2^2 * 2^487082 := Nat.mul_le_mul_left _ hu
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold C; decide)
  · apply disjoint_left.mpr
    intro q hq hq'
    have hl := (hm q hq).2.1
    have hu' := (hT q hq').2.2.1
    omega
  · intro p hp
    obtain ⟨hpr,hl,hns'⟩ := hm p hp
    exact ⟨hpr, by omega, inert_of_nonsquare hk x hx hpr hns'⟩
  · intro q hq
    obtain ⟨hp,ho,-,hd⟩ := hT q hq
    exact ⟨hp, by omega, odd_discr_divisor hi hsq hp (by omega) hd⟩
  · rw [hcount]
    exact tower_threshold.trans_le (by exact_mod_cast hct)

end Density
