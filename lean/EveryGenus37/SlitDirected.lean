import EveryGenus37.SlitContract
import Transfer.Sew.HyperbolicMetricSegments

/-!
Every isometric parameterized slit is represented by an oriented frame
on its entire parameter interval. The equality case in the logarithmic
height inequality gives uniqueness between the normalized endpoints.
-/

open Density Set UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups
noncomputable section
namespace EveryGenus37.Slit

private def inversion : Frames := ⟨!![(0:ℝ),-1;1,0],by simp⟩

private theorem inversion_vertical (t : ℝ) : inversion • vertical t = vertical (-t) := by
  apply UpperHalfPlane.coe_injective
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  suffices h : (-1:ℂ) / (vertical t:ℂ) = (vertical (-t):ℂ) by simpa [inversion] using h
  have hne : (vertical t:ℂ) ≠ 0 := fun he => by
    have hh := congrArg Complex.im he
    exact Real.exp_ne_zero t hh
  rw [div_eq_iff hne]
  apply Complex.ext <;> simp [vertical,Real.exp_neg,Real.exp_ne_zero]

private theorem path_at (z : ℍ) (t : ℝ) :
    ((path z.toSL2R t : ℍ) : ℂ) = (z.re:ℂ) + z.im * (vertical t : ℂ) := by
  rw [path,UpperHalfPlane.coe_specialLinearGroup_apply]
  let q : ℂ := Real.sqrt z.im
  have hn : q ≠ 0 := by simpa [q,Real.sqrt_ne_zero'] using z.im_pos
  have hq : q^2 = (z.im:ℂ) := by unfold q; rw [← Complex.ofReal_pow,Real.sq_sqrt z.im_pos.le]
  suffices h : (q * (vertical t:ℂ) + z.re / q) / (1 / q) =
      (z.re:ℂ) + z.im * (vertical t:ℂ) by simpa [q,toSL2R] using h
  rw [div_div_eq_mul_div,div_one,add_mul,div_mul_cancel₀ _ hn,mul_right_comm,← sq,hq,add_comm]

private theorem path_log (z v : ℍ) (hv : z.re = v.re) :
    path z.toSL2R (Real.log v.im - Real.log z.im) = v := by
  apply UpperHalfPlane.coe_injective
  rw [path_at]
  apply Complex.ext <;> simp [vertical,Real.exp_sub,Real.exp_log z.im_pos,Real.exp_log v.im_pos,hv]
  exact mul_div_cancel₀ _ z.im_pos.ne'

theorem align (x y : ℍ) :
    ∃ w : Frames, path w 0 = x ∧ path w (dist x y) = y := by
  obtain ⟨γ,hγ⟩ := SystolicGrowth.Sewn.exists_hyperbolic_vertical_normalization x y
  let z := γ • x
  let v := γ • y
  have hd : dist x y = |Real.log v.im - Real.log z.im| := by
    rw [← dist_smul γ x y,dist_of_re_eq hγ,Real.dist_eq,abs_sub_comm]
  have hs := path_log z v hγ
  have he : path z.toSL2R 0 = z := by simpa using (path_log z z rfl)
  rcases le_total 0 (Real.log v.im - Real.log z.im) with h | h
  · refine ⟨γ⁻¹ * z.toSL2R,?_,?_⟩
    · rw [path,mul_smul,inv_smul_eq_iff]; exact he
    · rw [hd,abs_of_nonneg h,path,mul_smul,inv_smul_eq_iff]; exact hs
  refine ⟨γ⁻¹ * (z.toSL2R * inversion),?_,?_⟩
  · rw [path,mul_smul,inv_smul_eq_iff,mul_smul,inversion_vertical,neg_zero]; exact he
  · rw [hd,abs_of_nonpos h,path,mul_smul,inv_smul_eq_iff,mul_smul,inversion_vertical,neg_neg]
    exact hs

private theorem vertical_unique {z : ℍ} {t r : ℝ} (ht : t ∈ Icc 0 r)
    (h0 : dist z (vertical 0) = t) (h1 : dist z (vertical r) = r-t) :
    z = vertical t := by
  have hl := dist_log_im_le z (vertical 0)
  have hr := dist_log_im_le z (vertical r)
  rw [h0,Real.dist_eq,abs_le] at hl
  rw [h1,Real.dist_eq,abs_le] at hr
  simp only [vertical,UpperHalfPlane.mk_im,Real.log_exp] at hl hr
  have hm : z.im = (vertical t).im := by
    change z.im = Real.exp t
    exact (Real.exp_log z.im_pos).symm.trans (congrArg Real.exp (by linarith))
  have he : dist z (vertical 0) = dist (vertical t) (vertical 0) := by
    rw [h0,dist_of_re_eq (show (vertical t).re = (vertical 0).re from rfl),Real.dist_eq]
    simp [vertical,abs_of_nonneg ht.1]
  have e := congrArg (fun x : ℝ => Real.sinh (x/2)) he
  simp only [sinh_half_dist,hm] at e
  have hp : 0 < 2 * Real.sqrt ((vertical t).im * (vertical 0).im) :=
    mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos (vertical t).im_pos (vertical 0).im_pos))
  have eq := congrArg (fun d : ℝ => d^2) ((div_left_inj' hp.ne').mp e)
  simp only [Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,hm,
    show (vertical t).re = 0 from rfl, show (vertical 0).re = 0 from rfl] at eq
  exact UpperHalfPlane.ext_re_im (by change z.re = 0; nlinarith) hm

theorem frame_of_directed {c : ℝ → ℍ} {L : ℝ} (hL : 0 < L) (hc : Directed c L) :
    ∃ w : Frames, ∀ t ∈ Icc 0 (L/2), path w t = c t := by
  have h0 := left_mem_Icc.mpr (half_pos hL).le
  have h1 := right_mem_Icc.mpr (half_pos hL).le
  obtain ⟨w,hw,hv⟩ := align (c 0) (c (L/2))
  rw [hc _ h0 _ h1, Real.dist_eq,zero_sub,abs_neg,abs_of_pos (half_pos hL)] at hv
  refine ⟨w,fun t ht => ?_⟩
  rw [path,smul_eq_iff_eq_inv_smul]
  symm
  apply vertical_unique ht
  · rw [← dist_smul w,smul_inv_smul,show w • vertical 0 = c 0 from hw,
      hc t ht 0 h0,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  · rw [← dist_smul w,smul_inv_smul,show w • vertical (L/2) = c (L/2) from hv,
      hc t ht _ h1,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2),neg_sub]

theorem frames_of_matched {p q r : ℕ} {X : Surface p} {Y : Surface q}
    {L : ℝ} {a b : Fin (r+1) → ℝ → ℍ} (hL : 0 < L) (h : Matched X Y L a b) :
    ∃ f g : Fin (r+1) → Frames, Matched X Y L (fun i => path (f i)) (fun i => path (g i)) := by
  choose f hf using fun i => frame_of_directed hL (h.1 i)
  choose g hg using fun i => frame_of_directed hL (h.2.1 i)
  refine ⟨f,g,fun _ s _ t _ => path_isometry _ s t,fun _ s _ t _ => path_isometry _ s t,?_⟩
  intro i j hij s hs t ht γ δ
  simp only [hf i s hs,hf j t ht,hg i s hs,hg j t ht]
  exact h.2.2 i j hij s hs t ht γ δ

theorem frame_configuration {p q r : ℕ} {X : Surface p} {Y : Surface q}
    {L : ℝ} {a b : Fin (r+1) → ℝ → ℍ} (hL : 0 < L)
    (hx : L ≤ sys X) (hy : L ≤ sys Y) (h : Matched X Y L a b) :
    ∃ f g : Fin (r+1) → Frames,
      Matched X Y L (fun i => path (f i)) (fun i => path (g i)) ∧
      Spaced (translates X f) L ∧ Spaced (translates Y g) L := by
  obtain ⟨f,g,hfg⟩ := frames_of_matched hL h
  refine ⟨f,g,hfg,translates_spaced hL hx f ?_,translates_spaced hL hy g ?_⟩
  · exact fun i j hij s hs t ht γ => (hfg.2.2 i j hij s hs t ht γ 1).1
  · exact fun i j hij s hs t ht δ => (hfg.2.2 i j hij s hs t ht 1 δ).2.1

end EveryGenus37.Slit

