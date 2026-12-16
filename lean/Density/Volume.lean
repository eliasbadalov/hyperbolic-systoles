import Density.Reduction
import Density.FiniteOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Real
open scoped MatrixGroups
namespace Density

/-- The algebraic volume factor in the given area normalization.
q is the norm of the one finite ramified prime. -/
noncomputable def volumeFactor (n : ℕ) (Δ Z q : ℝ) :=
  Δ * √Δ * Z * (q - 1) / (4 * Real.pi^2)^n

theorem denominator_bound (n : ℕ) :
    0 ≤ log ((4 * Real.pi^2)^n) ∧ log ((4 * Real.pi^2)^n) ≤ 6*scale n := by
  have h₁ : 1 ≤ 4 * Real.pi^2 := by nlinarith [Real.two_le_pi]
  have h₂ : 4 * Real.pi^2 ≤ 2^6 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  rw [log_pow]
  have hlog := log_le_log (by positivity : 0 < 4 * Real.pi^2) h₂
  rw [log_pow, Nat.cast_ofNat] at hlog
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (log_nonneg h₁),
    by unfold scale; linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]⟩

theorem logVolume_of_index {R : Type*} [CommRing R] [Finite R] {n g I h : ℕ}
    {Δ Z q : ℝ} (hΔ : 1 ≤ Δ) (hΔ' : Δ ≤ (2:ℝ)^(C*n))
    (hZ : 1 ≤ Z) (hZ' : Z ≤ 2^n) (hq : 2 ≤ q) (hq' : q ≤ 2^n)
    (hl : (A:ℝ) * scale n ≤ log (Nat.card R))
    (hu : log (Nat.card R) ≤ ((A:ℝ)+1)*scale n)
    (hcount : 4*h = n*U) (hi : I * 2^h = Nat.card SL(2,R))
    (hg : (g:ℝ)-1 = volumeFactor n Δ Z q * I) :
    Nonempty (LogVolume n g) := by
  have hcr : (0:ℝ) < Nat.card R := by exact_mod_cast Nat.card_pos
  have hci : 0 < I := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hi
    exact Nat.card_pos.ne' hi.symm
  have hD : 0 < Δ := by linarith
  have hZ₀ : 0 < Z := by linarith
  have hq₀ : 0 < q-1 := by linarith
  have hI : (0:ℝ) < I := by exact_mod_cast hci
  refine ⟨⟨log Δ, log Z, log (q-1), log ((4 * Real.pi^2)^n),
    log (Nat.card SL(2,R)), log (Nat.card R), ⟨log_nonneg hΔ, ?_⟩,
    ⟨log_nonneg hZ, ?_⟩, ⟨log_nonneg (by linarith), ?_⟩, denominator_bound n,
    ⟨hl,hu⟩, ⟨?_,?_⟩, ?_⟩⟩
  · refine (log_le_log hD hΔ').trans ?_
    rw [log_pow, Nat.cast_mul, mul_assoc, scale]
  · exact (log_le_log hZ₀ hZ').trans_eq (log_pow _ _)
  · exact (log_le_log hq₀ (by linarith : q-1 ≤ 2^n)).trans_eq (log_pow _ _)
  · have h := log_le_log (by positivity : (0:ℝ) < (Nat.card R:ℝ)^2)
      (by exact_mod_cast order_lower R : (Nat.card R:ℝ)^2 ≤ Nat.card SL(2,R))
    rwa [log_pow, Nat.cast_ofNat] at h
  · have h := log_le_log (show (0:ℝ) < Nat.card SL(2,R) by exact_mod_cast Nat.card_pos)
      (by exact_mod_cast order_upper R : (Nat.card SL(2,R):ℝ) ≤ (Nat.card R:ℝ)^3)
    rwa [log_pow, Nat.cast_ofNat] at h
  · have hc : 4*(h:ℝ) = (n:ℝ)*U := by exact_mod_cast hcount
    have hI' : (I:ℝ)*2^h = Nat.card SL(2,R) := by exact_mod_cast hi
    rw [hg, volumeFactor, log_mul (by positivity) hI.ne',
      log_div (by positivity) (by positivity), log_pow, log_mul (by positivity) hq₀.ne',
      log_mul (by positivity) hZ₀.ne', log_mul hD.ne' (by positivity), log_sqrt hD.le,
      ← hI', log_mul hI.ne' (by positivity), log_pow, scale]
    linarith only [congrArg (fun t : ℝ => t*log 2) hc]

end Density
