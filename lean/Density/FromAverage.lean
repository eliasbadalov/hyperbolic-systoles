import Density.FromMass
import Density.QOrbitBound

open NumberField Module Density.Quat
open scoped NumberField Classical
noncomputable section
namespace Density

def AverageInput : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E], Even (finrank ℚ E) →
    (discr E).natAbs ≤ 2^(C*finrank ℚ E) →
    ∀ (b : 𝓞 E), b ≠ 0 →
      ((Ideal.span {b}).absNorm:ℝ) ≤ 2^(finrank ℚ E) * Real.sqrt (discr E).natAbs →
      ∃ R : ℝ, 0 < R ∧ 2*covol b < R^(4*finrank ℚ E) ∧
        letI := (finite_normList (E := E) R).fintype
        covol b * (∑ a : normList E R, cost b (Ideal.span {a.val})) ≤
          (2:ℝ)^(549980*finrank ℚ E) * (4*R^2)^finrank ℚ E

theorem mass_budget {n : ℕ} {V R S : ℝ} (hn : 0 < n) (hv : 0 < V) (hr : 0 < R)
    (hs : V*S ≤ 2^(549980*n)*(4*R^2)^n) :
    32 * (4*R^2)^n * 2^n * S ≤ R^(4*n) / (2*V) * 2^(coverBits*n) := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (4*R^2)^n * 2^n * 2^6 * (V*S) := by ring
    _ ≤ (4*R^2)^n * 2^n * 2^6 * (2^(549980*n)*(4*R^2)^n) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = R^(4*n) * 2^(4*n+n+6+549980*n) := by
      rw [show 4*R^2 = (2:ℝ)^2 * R^2 by ring,mul_pow,← pow_mul,← pow_mul,
        pow_add,pow_add,pow_add,show 4*n = 2*n+2*n by omega,pow_add,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (by unfold coverBits; omega)) (by positivity)

theorem AverageInput.mass (h : AverageInput) : MassInput := by
  intro E _ _ _ he hd σ b s hb
  have hn : b ≠ 0 := fun e => s.split.ne' (by rw [e,map_zero])
  obtain ⟨R,hr,hv,ha⟩ := h E he hd b hn hb
  let := (finite_normList (E := E) R).fintype
  obtain ⟨F,hf⟩ := family_bound (R := R) b σ
  have hp := covol_pos hn
  refine ⟨R,R^(4*finrank ℚ E)/(2*covol b),F,by positivity,hr,?_,hf.trans
    (mass_budget (finrank_pos (R := ℚ) (M := E)) hp hr ha)⟩
  field_simp
  linarith

theorem density_from_average (ranks : Tower.RankInput) (average : AverageInput)
    (topology : SurfaceAreaInput) : DensityTheorem :=
  density_from_mass ranks average.mass topology

end Density
