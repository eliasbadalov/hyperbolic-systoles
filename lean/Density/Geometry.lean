/- General SL₂ trace estimates and generator proof adapted from
SystolicGrowth, BuserSarnak/BuserSarnak.lean and Core/SystolicCore.lean,
Apache-2.0. Changed imports, namespace, names and downstream bounds. -/
import Density.Statement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open scoped MatrixGroups UpperHalfPlane commutatorElement
open UpperHalfPlane Matrix.SpecialLinearGroup
namespace Density

theorem surfaceGroup_generator_ne_one {g : ℕ} (hg : 0 < g) :
    PresentedGroup.of ((⟨0, hg⟩, false) : Handle g) ≠ (1 : SurfaceGroup g) := by
  let a : Handle g := (⟨0, hg⟩, false)
  change PresentedGroup.of a ≠ 1
  let f : Handle g → Multiplicative ℤ :=
    fun x ↦ if x = a then Multiplicative.ofAdd 1 else 1
  have hrel : ∀ r ∈ ({relator g} : Set (FreeGroup (Handle g))),
      FreeGroup.lift f r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff.mp hr, relator, map_list_prod]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
  let phi : SurfaceGroup g →* Multiplicative ℤ := PresentedGroup.toGroup hrel
  intro h
  have hphi := congrArg phi h
  have himage : phi (PresentedGroup.of a) = f a := PresentedGroup.toGroup.of hrel
  rw [himage] at hphi
  have hone : f a = 1 := hphi.trans (map_one phi)
  simp only [f, ite_eq_left] at hone
  have hzero : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd hone
  norm_num at hzero

private theorem buserSarnak_re_smul_I (gamma : SL(2, ℝ)) :
    (gamma • (I : ℍ)).re =
      (gamma 0 0 * gamma 1 0 + gamma 0 1 * gamma 1 1) /
        (gamma 1 0 ^ 2 + gamma 1 1 ^ 2) := by
  have hco := UpperHalfPlane.coe_specialLinearGroup_apply gamma (I : ℍ)
  have hre := congrArg Complex.re hco
  change ((↑(gamma • (I : ℍ)) : ℂ).re) = _
  rw [hre]
  norm_num [Complex.div_re, Complex.normSq]
  ring

private theorem buserSarnak_im_smul_I (gamma : SL(2, ℝ)) :
    (gamma • (I : ℍ)).im = 1 / (gamma 1 0 ^ 2 + gamma 1 1 ^ 2) := by
  have hdet := gamma.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hco := UpperHalfPlane.coe_specialLinearGroup_apply gamma (I : ℍ)
  have him := congrArg Complex.im hco
  change ((↑(gamma • (I : ℍ)) : ℂ).im) = _
  rw [him]
  norm_num [Complex.div_im, Complex.normSq]
  have hdet' : gamma 0 0 * gamma 1 1 - gamma 1 0 * gamma 0 1 = 1 := by
    convert hdet using 1; ring
  calc
    gamma 0 0 * gamma 1 1 /
        (gamma 1 1 * gamma 1 1 + gamma 1 0 * gamma 1 0) -
      gamma 0 1 * gamma 1 0 /
        (gamma 1 1 * gamma 1 1 + gamma 1 0 * gamma 1 0) =
      (gamma 0 0 * gamma 1 1 - gamma 1 0 * gamma 0 1) /
        (gamma 1 1 * gamma 1 1 + gamma 1 0 * gamma 1 0) := by ring
    _ = 1 / (gamma 1 1 * gamma 1 1 + gamma 1 0 * gamma 1 0) :=
      congrArg (fun t : ℝ ↦
        t / (gamma 1 1 * gamma 1 1 + gamma 1 0 * gamma 1 0)) hdet'
    _ = (gamma 1 1 * gamma 1 1 + gamma 1 0 * gamma 1 0)⁻¹ := by simp
    _ = _ := by congr 1; ring

private theorem buserSarnak_cosh_smul_I (gamma : SL(2, ℝ)) :
    Real.cosh (dist (I : ℍ) (gamma • I)) =
      (gamma 0 0 ^ 2 + gamma 0 1 ^ 2 + gamma 1 0 ^ 2 + gamma 1 1 ^ 2) / 2 := by
  have hdet := gamma.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hdet' : gamma 0 0 * gamma 1 1 - gamma 1 0 * gamma 0 1 = 1 := by
    convert hdet using 1; ring
  have hD : gamma 1 0 ^ 2 + gamma 1 1 ^ 2 ≠ 0 := by
    intro hzero
    have hc : gamma 1 0 = 0 := by nlinarith [sq_nonneg (gamma 1 1)]
    have hd : gamma 1 1 = 0 := by nlinarith [sq_nonneg (gamma 1 0)]
    rw [hc, hd] at hdet'
    norm_num at hdet'
  rw [UpperHalfPlane.cosh_dist', buserSarnak_re_smul_I, buserSarnak_im_smul_I]
  norm_num [UpperHalfPlane.coe_I]
  field_simp [hD]
  linear_combination -(gamma 0 0 * gamma 1 1 - gamma 1 0 * gamma 0 1 + 1) * hdet'

private theorem buserSarnak_abs_trace_le_two_cosh_half_at_I (gamma : SL(2, ℝ)) :
    |(gamma : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤
      2 * Real.cosh (dist (I : ℍ) (gamma • I) / 2) := by
  have hdet := gamma.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hcosh := buserSarnak_cosh_smul_I gamma
  have hcosh_two : Real.cosh (dist (I : ℍ) (gamma • I)) =
      2 * Real.cosh (dist (I : ℍ) (gamma • I) / 2) ^ 2 - 1 := by
    calc
      Real.cosh (dist (I : ℍ) (gamma • I)) =
          Real.cosh (2 * (dist (I : ℍ) (gamma • I) / 2)) := by congr 1; ring
      _ = Real.cosh (dist (I : ℍ) (gamma • I) / 2) ^ 2 +
          Real.sinh (dist (I : ℍ) (gamma • I) / 2) ^ 2 := Real.cosh_two_mul _
      _ = 2 * Real.cosh (dist (I : ℍ) (gamma • I) / 2) ^ 2 - 1 := by
        nlinarith [Real.cosh_sq (dist (I : ℍ) (gamma • I) / 2)]
  have htrace_sq : (gamma 0 0 + gamma 1 1) ^ 2 ≤
      (2 * Real.cosh (dist (I : ℍ) (gamma • I) / 2)) ^ 2 := by
    nlinarith [hcosh, hcosh_two, sq_nonneg (gamma 0 1 - gamma 1 0)]
  have habs : |gamma 0 0 + gamma 1 1| ≤
      |2 * Real.cosh (dist (I : ℍ) (gamma • I) / 2)| := (sq_le_sq).mp htrace_sq
  simpa [Matrix.trace, Fin.sum_univ_two, abs_of_pos (Real.cosh_pos _)] using habs

private theorem buserSarnak_trace_conj (h gamma : SL(2, ℝ)) :
    ((h⁻¹ * gamma * h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (gamma : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  calc
    ((h⁻¹ * gamma * h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
        (((h⁻¹ * gamma : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)).trace := by
      rw [Matrix.SpecialLinearGroup.coe_mul]
    _ = (((h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((h⁻¹ * gamma : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)).trace :=
      Matrix.trace_mul_comm _ _
    _ = ((h * (h⁻¹ * gamma) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
      symm
      exact congrArg Matrix.trace (Matrix.SpecialLinearGroup.coe_mul h (h⁻¹ * gamma))
    _ = (gamma : Matrix (Fin 2) (Fin 2) ℝ).trace := by simp

private theorem buserSarnak_distance_conj (z : ℍ) (gamma : SL(2, ℝ)) :
    dist (I : ℍ) ((z.toSL2R⁻¹ * gamma * z.toSL2R) • I) =
      dist z (gamma • z) := by
  let h := z.toSL2R
  calc
    dist (I : ℍ) ((h⁻¹ * gamma * h) • I) =
        dist (h • I) (h • ((h⁻¹ * gamma * h) • I) ) := (dist_smul h _ _).symm
    _ = dist z (gamma • z) := by
      simp [h, mul_smul, UpperHalfPlane.toSL2R_smul_I]

theorem abs_trace_le_two_cosh_half_displacement (gamma : SL(2, ℝ)) (z : ℍ) :
    |(gamma : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤
      2 * Real.cosh (dist z (gamma • z) / 2) := by
  let h := z.toSL2R
  have hbase := buserSarnak_abs_trace_le_two_cosh_half_at_I (h⁻¹ * gamma * h)
  rw [buserSarnak_trace_conj h gamma, buserSarnak_distance_conj z gamma] at hbase
  exact hbase

noncomputable def realTrace (γ : SL(2, ℝ)) : ℝ :=
  (γ : Matrix (Fin 2) (Fin 2) ℝ).trace

theorem displacement_of_trace (γ : SL(2, ℝ)) (z : ℍ) (t : ℝ)
    (ht : 2 * Real.exp (t / 2) < |realTrace γ|) :
    t < dist z (γ • z) := by
  have h := ht.trans_le (abs_trace_le_two_cosh_half_displacement γ z)
  rw [Real.cosh_eq] at h
  have hd : 0 ≤ dist z (γ • z) := dist_nonneg
  have he := Real.exp_le_exp.mpr (show -(dist z (γ • z) / 2) ≤ dist z (γ • z) / 2 by linarith)
  have hlt : Real.exp (t / 2) < Real.exp (dist z (γ • z) / 2) := by linarith
  linarith [Real.exp_lt_exp.mp hlt]

theorem displacements_nonempty {g : ℕ} (X : Surface g) (hg : 0 < g) :
    (displacements X).Nonempty := by
  let a : SurfaceGroup g := PresentedGroup.of ((⟨0, hg⟩, false) : Handle g)
  let γ := X.marking.symm a
  have hγ : γ ≠ 1 := by
    intro h
    apply surfaceGroup_generator_ne_one hg
    simpa [γ, a] using congrArg X.marking h
  exact ⟨_, γ, hγ, I, rfl⟩

theorem surface_of_trace {g : ℕ} (hg : 2 ≤ g)
    (Γ : Subgroup SL(2, ℝ))
    (hc : IsCompact (Set.univ : Set (MulAction.orbitRel.Quotient Γ ℍ)))
    (mark : Γ ≃* SurfaceGroup g) {t : ℝ} (ht : 0 < t)
    (bound : ∀ γ : Γ, γ ≠ 1 → 2 * Real.exp (t / 2) < |realTrace γ|) :
    ∃ X : Surface g, X.Γ = Γ ∧ t ≤ sys X := by
  have lower (γ : Γ) (hγ : γ ≠ 1) (z : ℍ) : t < dist z (γ • z) :=
    displacement_of_trace γ z t (bound γ hγ)
  have free : ∀ γ : Γ, ∀ z : ℍ, γ • z = z → γ = 1 := by
    intro γ z h
    by_contra hγ
    have hpos := ht.trans (lower γ hγ z)
    rw [h, dist_self] at hpos
    exact lt_irrefl _ hpos
  have hd : IsDiscrete (Γ : Set SL(2, ℝ)) := by
    apply isDiscrete_iff_discreteTopology.mpr
    change DiscreteTopology Γ
    apply discreteTopology_of_isOpen_singleton_one
    have heq : ({1} : Set Γ) = {γ : Γ | dist I ((γ : SL(2, ℝ)) • I) < t} := by
      ext γ
      change γ = 1 ↔ dist I (γ • I) < t
      constructor
      · rintro rfl
        simpa using ht
      · intro h
        by_contra hγ
        exact (not_lt_of_ge (lower γ hγ I).le) h
    rw [heq]
    exact isOpen_lt (continuous_const.dist (continuous_subtype_val.smul continuous_const))
      continuous_const
  let X : Surface g := ⟨Γ, hd, free, hc, by infer_instance, mark⟩
  refine ⟨X, rfl, le_csInf (displacements_nonempty X (by omega)) ?_⟩
  rintro _ ⟨γ, hγ, z, rfl⟩
  exact (lower γ hγ z).le

end Density
