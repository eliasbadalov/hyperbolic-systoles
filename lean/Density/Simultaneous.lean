import Mathlib.Algebra.BigOperators.Associated
import Density.Averaging
import Density.Variance

open Finset
namespace Density.Primes
open scoped Classical

def auxiliaryProduct (T : Finset ℕ) := ∏ q ∈ T, q

set_option exponentiation.threshold 28000 in
/-- This theorem is uniform in every band. No enumeration or list
of primes is used. The index i labels the width i+31. -/
theorem simultaneous (T : Finset ℕ) (hc : T.card = 23000)
    (ht : ∀ q ∈ T, q.Prime ∧ 2^10 < q ∧ q < 2^20)
    (S : ℕ → Finset ℕ)
    (hband : ∀ i < 13471, ∀ p ∈ S i, p.Prime ∧ 2^(i+30) < p ∧ p < 2^(i+31))
    (hsize : ∀ i : ℕ, i < 13471 → (2:ℝ)^(i+30) < ((i:ℝ)+31) * (S i).card) :
    ∃ t : ℕ, 0 < t ∧ t < 2^27082 ∧ losses T t < 1000 ∧
      ∀ i < 13471, 49/100 * ((S i).card:ℝ) ≤ (passing (S i) (auxiliaryProduct T) t).card := by
  let P := auxiliaryProduct T
  let H : ℕ := 2^27082
  let M : ℝ := 2^27002
  have hH : 1024 ≤ H := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 10 ≤ 27082)
  have hM : M = (H:ℝ)/2^80 := by
    unfold M H
    rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [eq_div_iff (by positivity : (2:ℝ)^80 ≠ 0), ← pow_add]
  have hbig (i : ℕ) (hi : i < 13471) (p : ℕ) (hp : p ∈ S i) : 2^20 < p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 20 ≤ i+30))
      (hband i hi p hp).2.1
  have hn (i : ℕ) (hi : i < 13471) : (S i).Nonempty := by
    apply card_pos.mp
    by_contra! h
    have h' := hsize i hi
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at h'
    exact (by positivity : (0:ℝ) < 2^(i+30)).not_gt h'
  have good (i : ℕ) (hi : i < 13471) (p : ℕ) (hp : p ∈ S i) :
      p.Prime ∧ 2 < p ∧ ¬ p ∣ P := by
    have h := hbig i hi p hp
    have pp := (hband i hi p hp).1
    refine ⟨pp, by omega, ?_⟩
    intro hdiv
    obtain ⟨q, hq, hd⟩ := (pp.prime.dvd_finsetProd_iff (fun q => q)).mp hdiv
    exact (Nat.not_dvd_of_pos_of_lt (ht q hq).1.pos ((ht q hq).2.2.trans h)) hd
  have hpq (i : ℕ) (hi : i < 13471) (p : ℕ) (hp : p ∈ S i) (q : ℕ) (hq : q ∈ S i) :
      (p:ℝ) * q ≤ M := by
    have ub (p : ℕ) (hp : p ∈ S i) : p ≤ 2^13501 :=
      (hband i hi p hp).2.2.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h := Nat.mul_le_mul (ub p hp) (ub q hq)
    rw [← pow_add] at h
    unfold M
    exact_mod_cast h
  have est (i : ℕ) (hi : i < 13471) :
      ∑ t ∈ range H, penalty (S i) P t ≤
        12500 * ((H:ℝ) * (((i:ℝ)+31)/2^(i+30)) + (H:ℝ)/2^80) := by
    have hv := penalty_sum (S i) P H M (hn i hi) (by unfold M; positivity) (good i hi) (hpq i hi)
    rw [hM] at hv
    refine hv.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by norm_num))
    have hn' : (0:ℝ) < (S i).card := by exact_mod_cast card_pos.mpr (hn i hi)
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hn' (by positivity)).mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsize i hi).le (by positivity)
  obtain ⟨t, hlt, hp, hl, he⟩ := simultaneous_average H hH T
    (fun q hq => (ht q hq).2.1) hc (fun i => penalty (S i) P)
    (by intros; unfold penalty; positivity) est
  refine ⟨t, hp, hlt, hl, fun i hi => enough_of_penalty _ _ _ (hn i hi) ?_ (he i hi)⟩
  intro p h
  have := hbig i hi p h
  omega

end Density.Primes
