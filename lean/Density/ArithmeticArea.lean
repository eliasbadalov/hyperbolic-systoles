import Density.FromAverage
import Density.AverageBudget

open NumberField Module Finset
open scoped NumberField Classical
noncomputable section
namespace Density
open Quat Average

theorem average_input : AverageInput := by
  intro E _ _ _ _ hd b hb hn
  obtain ⟨C₀,hC⟩ := whole_box E
  let V := covol b
  let R := max 1 (max C₀ (2*V)) + 1
  have hr : 1 ≤ R := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hr' := zero_lt_one.trans_le hr
  have hc : C₀ ≤ 4*R^2 := calc
    _ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_add_of_nonneg_right zero_le_one)
    _ ≤ _ := by nlinarith
  have hdeg := finrank_pos (R := ℚ) (M := E)
  have hv : 2*V < R^(4*finrank ℚ E) := by
    have h : 2*V < R := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt
      (lt_add_one _)
    exact h.trans_le (by simpa using pow_le_pow_right₀ hr (show 1 ≤ 4*finrank ℚ E by omega))
  refine ⟨R,hr',hv,?_⟩
  let := (finite_normList (E := E) R).fintype
  let B := Ideal.span {2*b}
  have hB : B ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero (by norm_num) hb)
  have ht := tau_bound hB
  have he : (B.absNorm:ℝ) = 2^(finrank ℚ E) * (Ideal.span {b}).absNorm := by
    unfold B
    rw [← Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul]
    have h := Ideal.absNorm_span_natCast (S := 𝓞 E) 2
    rw [RingOfIntegers.rank,Nat.cast_ofNat] at h
    rw [h,Nat.cast_pow,Nat.cast_ofNat]
  rw [he] at ht
  let D := |(embedMat E).det|
  have hp : 0 < D := abs_pos.mpr (embed_ne E)
  have hs : D^2 = ((discr E).natAbs:ℝ) := abs_embed E
  have hs' : Real.sqrt (discr E).natAbs = D := by rw [← hs,Real.sqrt_sq hp.le]
  rw [hs'] at hn
  have hmean := mean_bound b hB (fun a : normList E R => Ideal.span {a.val})
    (fun a => mt Ideal.span_singleton_eq_bot.mp a.property.1) hp.le
    (pow_nonneg (root_nonneg hp.le) 20)
    (by rw [← pow_mul,show 20*5 = (25:ℕ)*4 by decide,pow_mul,root_pow hp.le])
    (hC R hr' hc) (ideal_points hr')
  have h := budget hdeg hp (by positivity) (tau_pos hB).le (by positivity)
    (by rw [hs]; exact_mod_cast hd) hn ht hmean
  rw [hs] at h
  exact h

theorem order_control : OrderControlInput := average_input.mass.control

/-- All arithmetic surface construction after the unramified tower,
conditional only on the two indicated inputs. -/
theorem density_from_ranks (ranks : Tower.RankInput) (topology : SurfaceAreaInput) :
    DensityTheorem :=
  density_from_average ranks average_input topology

theorem density_from_tower (tower : RealTowerInput) (topology : SurfaceAreaInput) :
    DensityTheorem :=
  density_from_control tower order_control topology

end Density
