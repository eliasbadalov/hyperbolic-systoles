import EveryGenus37.SlitMany
import EveryGenus37.SlitSlide

/-!
Opening the doubled interval. A transverse displacement vanishes at the
tips and has opposite signs on the two open banks. At either tip the
longitudinal dilation moves the point strictly beyond the slit. This is
a continuous push for the cut topology, including bank changes at tips.
-/

open Set Real
open scoped UpperHalfPlane unitInterval
noncomputable section
namespace EveryGenus37.Slit

variable {L : ℝ} {w : Frames}

def amplitude (q : AddCircle L) : ℝ :=
  dist q (-(‖q‖ : AddCircle L)) - dist q (‖q‖ : AddCircle L)

theorem continuous_amplitude : Continuous (amplitude (L := L)) := by
  have hc := (wrap L).continuous.comp (show Continuous fun q : AddCircle L => ‖q‖ from continuous_norm)
  exact (continuous_id.dist hc.neg).sub (continuous_id.dist hc)

private theorem norm_param (hL : 0 < L) (w : Frames) (z : ℍ) :
    ‖(param w L z : AddCircle L)‖ = param w L z := by
  have hp : param w L z ∈ Icc 0 (L / 2) := by
    have h := coordinate_mem (path w 0) (path w (L / 2)) z
    rw [path_isometry, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hL)] at h
    exact h
  rw [(AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr
    (by rw [abs_of_pos hL, abs_of_nonneg hp.1]; exact hp.2), abs_of_nonneg hp.1]

theorem amplitude_pos_bank (hL : 0 < L) (w : Frames) (z : ℍ) :
    0 ≤ amplitude (param w L z : AddCircle L) := by
  rw [amplitude, norm_param hL, dist_self, sub_zero]
  exact dist_nonneg

theorem amplitude_neg_bank (hL : 0 < L) (w : Frames) (z : ℍ) :
    amplitude (-(param w L z : AddCircle L)) ≤ 0 := by
  rw [amplitude, norm_neg, norm_param hL, dist_self, zero_sub]
  exact neg_nonpos.mpr dist_nonneg

theorem amplitude_ne_zero (hL : 0 < L) (w : Frames) {s : ℝ} (hs : s ∈ Ioo 0 (L / 2))
    (q : AddCircle L) (h : (path w s,q) ∈ Cut w L) : amplitude q ≠ 0 := by
  let : Fact (0 < L) := ⟨hL⟩
  have hn : (s : AddCircle L) ≠ -(s : AddCircle L) := by
    intro he
    have he' := eq_neg_iff_add_eq_zero.mp he
    rw [← AddCircle.coe_add] at he'
    exact (show s + s ≠ 0 by linarith [hs.1])
      ((AddCircle.coe_eq_zero_iff_of_mem_Ico
        (show s + s ∈ Ico 0 L from ⟨by linarith [hs.1],by linarith [hs.2]⟩)).mp he')
  have hp : param w L (path w s) = s := by
    rw [param_on_line w hL, min_eq_right hs.2.le, max_eq_right hs.1.le]
  have he := h.imp And.right And.right
  change q = (param w L (path w s) : AddCircle L) ∨ q = -(param w L (path w s) : AddCircle L) at he
  rcases he with rfl | rfl
  · rw [amplitude, norm_param hL, hp, dist_self, sub_zero]
    exact (dist_pos.mpr hn).ne'
  · rw [amplitude, norm_neg, norm_param hL, hp, dist_self, zero_sub]
    exact neg_ne_zero.mpr (dist_pos.mpr (Ne.symm hn)).ne'

def expandAxis (L s r : ℝ) := s + r * (s - L / 4)

def pushed (w : Frames) (z : ℍ) (q : AddCircle L) (r : ℝ) : ℍ :=
  w • (⟨⟨(w⁻¹ • z).re + r * amplitude q, exp (expandAxis L (axis w z) r)⟩, exp_pos _⟩ : ℍ)

theorem pushed_side (w : Frames) (z : ℍ) (q : AddCircle L) (r : ℝ) :
    (w⁻¹ • pushed w z q r).re = (w⁻¹ • z).re + r * amplitude q := by
  rw [pushed, inv_smul_smul]
  rfl

theorem pushed_axis (w : Frames) (z : ℍ) (q : AddCircle L) (r : ℝ) :
    axis w (pushed w z q r) = expandAxis L (axis w z) r := by
  rw [axis, pushed, inv_smul_smul]
  exact log_exp _

theorem pushed_zero (w : Frames) (z : ℍ) (q : AddCircle L) : pushed w z q 0 = z := by
  rw [pushed, smul_eq_iff_eq_inv_smul]
  refine UpperHalfPlane.ext_re_im ?_ ?_
  · change (w⁻¹ • z).re + 0 * amplitude q = _
    rw [zero_mul, add_zero]
  · change exp (expandAxis L (axis w z) 0) = (w⁻¹ • z).im
    simp [expandAxis, axis, exp_log (w⁻¹ • z).im_pos]

theorem pushed_continuous {A : Type*} [TopologicalSpace A] (w : Frames)
    {z : A → ℍ} {q : A → AddCircle L} {r : A → ℝ}
    (hz : Continuous z) (hq : Continuous q) (hr : Continuous r) :
    Continuous (fun x => pushed w (z x) (q x) (r x)) := by
  unfold pushed
  refine Continuous.const_smul ?_ w
  apply Continuous.upperHalfPlaneMk
  have hx := (UpperHalfPlane.continuous_re.comp (hz.const_smul w⁻¹)).add
    (hr.mul (continuous_amplitude.comp hq))
  have ha := (continuous_axis w).comp hz
  have hy : Continuous (fun x => exp (expandAxis L (axis w (z x)) (r x))) :=
    continuous_exp.comp (ha.add (hr.mul (ha.sub continuous_const)))
  exact Complex.equivRealProdCLM.symm.continuous.comp (hx.prodMk hy)

theorem pushed_away {z : ℍ} {q : AddCircle L} {r : ℝ} (hL : 0 < L)
    (h : (z,q) ∈ Cut w L) (hr : 0 < r) :
    pushed w z q r ∉ slitSet w (L / 2) := by
  rintro ⟨s,hs,he⟩
  have hside : (w⁻¹ • z).re + r * amplitude q = 0 := by
    rw [← pushed_side, ← he, path, inv_smul_smul]
    rfl
  have hzero : (w⁻¹ • z).re = 0 ∧ amplitude q = 0 := by
    simp only [Cut, mem_ofPred_eq] at h
    rcases h with ⟨hx,rfl⟩ | ⟨hx,rfl⟩
    · have ha := amplitude_pos_bank hL w z
      have hb := mul_nonneg hr.le ha
      have h0 : (w⁻¹ • z).re = 0 := by linarith
      rw [h0, zero_add] at hside
      exact ⟨h0,(mul_eq_zero.mp hside).resolve_left hr.ne'⟩
    · have ha := amplitude_neg_bank hL w z
      have hb := mul_nonpos_of_nonneg_of_nonpos hr.le ha
      have h0 : (w⁻¹ • z).re = 0 := by linarith
      rw [h0, zero_add] at hside
      exact ⟨h0,(mul_eq_zero.mp hside).resolve_left hr.ne'⟩
  have heq : s = expandAxis L (axis w z) r := by
    rw [← pushed_axis w z q r, ← he, axis_path]
  unfold expandAxis at heq
  have haxis : axis w z ∈ Ioo 0 (L / 2) := by
    constructor
    · by_contra! hn
      nlinarith [hs.1, mul_pos hr hL]
    · by_contra! hn
      nlinarith [hs.2, mul_pos hr hL]
  have hz : path w (axis w z) = z := by
    rw [path, smul_eq_iff_eq_inv_smul]
    exact UpperHalfPlane.ext_re_im hzero.1.symm (exp_log (w⁻¹ • z).im_pos)
  exact amplitude_ne_zero hL w haxis q (by rw [hz]; exact h) hzero.2

end EveryGenus37.Slit

