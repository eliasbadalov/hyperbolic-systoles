import Density.Periods

open Finset
noncomputable section
namespace Density.Primes

def losses (T : Finset ℕ) (t : ℕ) := (T.filter (· ∣ t)).card

theorem auxiliary_sum (T : Finset ℕ) (H : ℕ)
    (ht : ∀ q ∈ T, 1024 < q) :
    ∑ t ∈ range H, (losses T t : ℝ) ≤ (T.card:ℝ) * ((H:ℝ)/1024 + 1) := by
  have each (q : ℕ) (hq : q ∈ T) :
      ∑ t ∈ range H, (if q ∣ t then (1:ℝ) else 0) ≤ (H:ℝ)/1024 + 1 := by
    let U := (range H).filter (q ∣ ·)
    have hc : U.card ≤ H / q + 1 := by
      rw [← card_range (H / q + 1)]
      apply card_le_card_of_injOn (fun t => t/q)
      · intro t h
        exact mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (mem_range.mp (mem_filter.mp h).1).le))
      · intro s hs t ht hst
        have h := congrArg (fun x => q*x) hst
        exact (Nat.mul_div_cancel' (mem_filter.mp hs).2).symm.trans
          (h.trans (Nat.mul_div_cancel' (mem_filter.mp ht).2))
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hq' := ht q hq
    have hz : 1024 * (H/q) ≤ H :=
      (Nat.mul_le_mul_right _ hq'.le).trans (Nat.mul_div_le H q)
    have h : 1024*U.card ≤ H+1024 := by omega
    have h' : 1024*(U.card:ℝ) ≤ H+1024 := by exact_mod_cast h
    change (U.card:ℝ) ≤ _
    linarith
  have heq (t : ℕ) : (losses T t : ℝ) = ∑ q ∈ T, (if q ∣ t then (1:ℝ) else 0) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp_rw [heq]
  rw [sum_comm]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum each

def tailCost (i : ℕ) : ℝ := ((i:ℝ)+32) / 2^(i+29)

theorem tail_step (i : ℕ) :
    ((i:ℝ)+31) / 2^(i+30) = tailCost i - tailCost (i+1) := by
  unfold tailCost
  rw [show i+1+29 = i+30 by omega, show i+30 = (i+29)+1 by omega, pow_succ]
  push_cast
  field_simp
  ring

theorem tail_estimate (r : ℕ) :
    ∑ i ∈ range r, ((i:ℝ)+31)/2^(i+30) ≤ 32/2^29 := by
  simp_rw [tail_step]
  rw [sum_range_sub', show tailCost 0 = 32/2^29 by norm_num [tailCost]]
  exact sub_le_self _ (by unfold tailCost; positivity)

theorem simultaneous_average (H : ℕ) (hH : 1024 ≤ H) (T : Finset ℕ)
    (ht : ∀ q ∈ T, 1024 < q) (hc : T.card = 23000)
    (w : ℕ → ℕ → ℝ) (hw : ∀ i t, 0 ≤ w i t)
    (hs : ∀ i < 13471, ∑ t ∈ range H, w i t ≤
      12500 * ((H:ℝ) * (((i:ℝ)+31)/2^(i+30)) + (H:ℝ)/2^80)) :
    ∃ t < H, 0 < t ∧ losses T t < 1000 ∧ ∀ i < 13471, w i t < 1 := by
  have hh : (1024:ℝ) ≤ H := by exact_mod_cast hH
  let W (t : ℕ) := ∑ i ∈ range 13471, w i t
  have hW : ∑ t ∈ range H, W t ≤ (H:ℝ)/500 := by
    unfold W
    rw [sum_comm]
    refine (sum_le_sum (fun i hi => hs i (mem_range.mp hi))).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    have hx := mul_le_mul_of_nonneg_left (tail_estimate 13471) (Nat.cast_nonneg (α := ℝ) H)
    norm_num only [Nat.cast_ofNat]
    linarith
  have ha := auxiliary_sum T H ht
  rw [hc] at ha
  norm_num only [Nat.cast_ofNat] at ha
  have hex : ∃ t ∈ range H, 1000 * W t + (losses T t:ℝ) < 1000 := by
    by_contra! hn
    have hx := sum_le_sum hn
    rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hx
    linarith
  obtain ⟨t, htr, hb⟩ := hex
  have hn : 0 ≤ W t := sum_nonneg (fun i _ => hw i t)
  have hl : losses T t < 1000 := by
    exact_mod_cast (show (losses T t:ℝ) < 1000 by linarith)
  refine ⟨t, mem_range.mp htr, ?_, hl, ?_⟩
  · by_contra! h
    obtain rfl : t = 0 := by omega
    simp [losses, hc] at hl
  · intro i hi
    have h : w i t ≤ W t := single_le_sum (f := fun j => w j t)
      (fun j _ => hw j t) (mem_range.mpr hi)
    linarith [Nat.cast_nonneg (α := ℝ) (losses T t)]

end Density.Primes
