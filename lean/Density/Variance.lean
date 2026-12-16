import Density.Periods

open Finset
open scoped Classical
noncomputable section
namespace Density.Primes

def total (S : Finset ℕ) (P t : ℕ) : ℝ := ∑ p ∈ S, centered P p t

def passing (S : Finset ℕ) (P t : ℕ) : Finset ℕ :=
  S.filter (fun p => ¬IsSquare ((P:ZMod p) * t))

theorem second_moment (S : Finset ℕ) (P H : ℕ) (M : ℝ)
    (hm : 0 ≤ M)
    (hs : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ P)
    (hmul : ∀ p ∈ S, ∀ q ∈ S, (p:ℝ)*q ≤ M) :
    ∑ t ∈ range H, (total S P t)^2 ≤ (S.card:ℝ)*H + (S.card:ℝ)^2 * M := by
  have pair (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) :
      ∑ t ∈ range H, centered P p t * centered P q t ≤
        (if p = q then (H:ℝ) else 0) + M := by
    obtain ⟨h₁, h₂, h₃⟩ := hs p hp
    obtain ⟨h₄, h₅, -⟩ := hs q hq
    by_cases he : p = q
    · subst q
      rw [ite_eq_left rfl]
      refine le_trans ?_ (le_add_of_nonneg_right hm)
      have h (t : ℕ) : centered P p t * centered P p t ≤ 1 := by
        have ht := centered_abs_le P p h₂ t
        nlinarith [sq_abs (centered P p t), abs_nonneg (centered P p t)]
      simpa using sum_le_sum (s := range H) (fun t _ => h t)
    · rw [ite_eq_right he, zero_add]
      let : Fact p.Prime := ⟨h₁⟩
      let : Fact q.Prime := ⟨h₄⟩
      exact (le_abs_self _).trans ((covariance P p q H h₂ h₅
        ((Nat.coprime_primes h₁ h₄).mpr he) h₃).trans (hmul p hp q hq))
  calc
    _ = ∑ p ∈ S, ∑ q ∈ S, ∑ t ∈ range H, centered P p t * centered P q t := by
      simp only [total, pow_two]
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, ((if p = q then (H:ℝ) else 0) + M) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => pair p hp q hq
    _ = _ := by
      simp [sum_add_distrib, nsmul_eq_mul]
      ring

theorem total_eq (S : Finset ℕ) (P t : ℕ) :
    total S P t = ((passing S P t).card:ℝ) - ∑ p ∈ S, μ p := by
  unfold total centered passing hit
  rw [sum_sub_distrib]
  congr 1
  have eq (p : ℕ) : (if IsSquare ((P:ZMod p)*t) then (0:ℝ) else 1) =
      (if ¬ IsSquare ((P:ZMod p)*t) then 1 else 0) := by simp
  simp_rw [eq]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

def penalty (S : Finset ℕ) (P t : ℕ) := 12500 * (total S P t)^2 / (S.card:ℝ)^2

theorem enough_of_penalty (S : Finset ℕ) (P t : ℕ) (hS : S.Nonempty)
    (hbig : ∀ p ∈ S, 1000 ≤ p) (h : penalty S P t < 1) :
    49/100 * (S.card : ℝ) ≤ (passing S P t).card := by
  have hμ : 499/1000 * (S.card:ℝ) ≤ ∑ p ∈ S, μ p := by
    have aux (p : ℕ) (hp : p ∈ S) : (499:ℝ)/1000 ≤ μ p := by
      have hl : (1000:ℝ) ≤ p := by exact_mod_cast hbig p hp
      unfold μ
      apply (le_div_iff₀ (by linarith : 0 < 2*(p:ℝ))).mpr
      linarith
    simpa [nsmul_eq_mul, mul_comm] using sum_le_sum aux
  have hn : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  unfold penalty at h
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < (S.card:ℝ)^2)] at h
  by_contra! hl
  have ht : total S P t < -(9/1000) * S.card := by rw [total_eq]; linarith
  have hs := mul_self_lt_mul_self (by positivity : (0:ℝ) ≤ 9/1000*S.card)
    (show (9:ℝ)/1000*S.card < -total S P t by linarith)
  nlinarith [sq_nonneg (S.card:ℝ)]

theorem penalty_sum (S : Finset ℕ) (P H : ℕ) (M : ℝ) (hS : S.Nonempty)
    (hm : 0 ≤ M) (hs : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ P)
    (hmul : ∀ p ∈ S, ∀ q ∈ S, (p:ℝ)*q ≤ M) :
    ∑ t ∈ range H, penalty S P t ≤ 12500 * ((H:ℝ)/S.card + M) := by
  have hn : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  unfold penalty
  simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
  rw [← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (second_moment S P H M hm hs hmul) (by norm_num : (0:ℝ) ≤ 12500)) (sq_nonneg _)).trans ?_
  apply le_of_eq
  field_simp

end Density.Primes
