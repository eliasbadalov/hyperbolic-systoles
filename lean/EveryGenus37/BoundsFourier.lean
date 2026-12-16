import EveryGenus37.BoundsPacking
import Density.CubeMap

/-! Fourfold interval convolution. The original two-interval push is
used twice with half the target halfwidth. -/
noncomputable section
namespace EveryGenus37.Bounds
open Density.Box MeasureTheory UnitAddTorus Finset
open scoped Classical
attribute [local instance] Measure.Subtype.measureSpace segment_probability

variable {I : Type} [Fintype I]

abbrev Quad (I : Type) := (Cube I × Cube I) × (Cube I × Cube I)

def quad (w : I → ℝ) (t : Quad I) : I → ℝ :=
  diff (fun i => w i / 2) t.1 + diff (fun i => w i / 2) t.2

omit [Fintype I] in
theorem quad_box {w : I → ℝ} (hw : ∀ i, 0 < w i) (t : Quad I) (i : I) :
    |quad w t i| ≤ w i := by
  have h (j) := half_pos (hw j)
  unfold quad
  rw [Pi.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add (in_box h t.1 i) (in_box h t.2 i)).trans_eq
    (add_halves _))

def quadPush (M : I → I → ℝ) (w : I → ℝ) (t : Quad I) :=
  torus M (quad w t)

theorem quad_cont (M : I → I → ℝ) (w : I → ℝ) : Continuous (quadPush M w) := by
  apply continuous_pi
  intro i
  apply (AddCircle.continuous_mk' (1:ℝ)).comp
    (show Continuous fun t : Quad I => coords M (quad w t) i by
      simp only [coords, quad, Pi.add_apply, diff]
      fun_prop)

theorem char_sum (M : I → I → ℝ) (n : I → ℤ) (x y : I → ℝ) :
    mFourier n (torus M (x+y)) = mFourier n (torus M x) * mFourier n (torus M y) := by
  change (∏ i, fourier (n i) (coords M (x+y) i : UnitAddCircle)) =
    (∏ i, fourier (n i) (coords M x i : UnitAddCircle)) *
    (∏ i, fourier (n i) (coords M y i : UnitAddCircle))
  rw [← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  simp only [fourier_coe_apply, coords, Pi.add_apply, mul_add, sum_add_distrib,
    Complex.ofReal_add, Complex.ofReal_one, div_one, Complex.exp_add]

theorem quad_moment (M : I → I → ℝ) (w : I → ℝ) (n : I → ℤ) :
    ‖moment (Measure.map (quadPush M w) volume) n‖ =
      (∏ i, ‖amplitude (freq M w n i / 2)‖ ^ 2) ^ 2 := by
  rw [moment, integral_map (quad_cont M w).aemeasurable
    (mFourier n).continuous.aestronglyMeasurable]
  let v := fun i => w i / 2
  let f := fun z : Cube I × Cube I => mFourier n (push M v z)
  have he : (fun t => mFourier n (quadPush M w t)) = (fun t : Quad I => f t.1 * f t.2) :=
    funext fun _ => char_sum M n _ _
  have hf : ‖∫ z, f z‖ = ∏ i, ‖amplitude (freq M w n i / 2)‖ ^ 2 := by
    have h := push_moment M v n
    rw [moment, integral_map (continuous_push M v).aemeasurable
      (mFourier n).continuous.aestronglyMeasurable] at h
    simpa only [f, v, freq, ← mul_div_assoc] using h
  rw [he, Measure.volume_eq_prod, integral_prod_mul f f, norm_mul, hf, sq]

theorem amplitude_half (x : ℝ) : ‖amplitude (x / 2)‖ ^ 2 ≤ decay x := by
  unfold decay
  rcases le_total |x| 1 with h | h
  · rw [max_eq_left h, one_pow, div_one]
    exact pow_le_one₀ (norm_nonneg _) (amplitude_le _)
  · rw [max_eq_right h, le_div_iff₀ (by positivity : 0 < |x| ^ 2), sq_abs]
    linarith only [amplitude_decay (x / 2)]

theorem decay_product (x : I → ℝ) (low : 12 ^ Fintype.card I ≤ ∏ i, |x i|) :
    ∏ i, decay (x i) ≤ 1 / (12 ^ Fintype.card I : ℝ) ^ 2 := by
  have h : (12 : ℝ) ^ Fintype.card I ≤ ∏ i, max 1 |x i| :=
    low.trans (prod_le_prod₀ (fun i _ => abs_nonneg _) (fun _ _ => le_max_right _ _))
  simp only [decay, prod_div_distrib, prod_const_one, prod_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h _)

theorem quad_tail [Nonempty I] (M : I → I → ℝ) (w : I → ℝ)
    (sep : ∀ n ≠ 0, 12 ^ Fintype.card I ≤ ∏ i, |freq M w n i|) :
    OffZero (Measure.map (quadPush M w) volume) ((1 / 24 : ℝ) ^ Fintype.card I) := by
  intro s hs
  let x := fun a : s => freq M w a.val
  have far (a b : s) (ne : a ≠ b) : 1 < ∏ i, |x a i - x b i| := by
    have h := sep (a.val - b.val) (sub_ne_zero.mpr (fun e => ne (Subtype.ext e)))
    have p : (1 : ℝ) < 12 ^ Fintype.card I :=
      one_lt_pow₀ (by norm_num) Fintype.card_pos.ne'
    simpa only [x, freq, Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib] using p.trans_le h
  apply fourier_tail _ (packing x far)
  rw [← sum_attach, sum_div]
  apply sum_le_sum
  intro a _
  rw [quad_moment]
  have h := sep a.val (fun e => hs (e ▸ a.property))
  have b : (∏ i, ‖amplitude (x a i / 2)‖ ^ 2) ≤ ∏ i, decay (x a i) :=
    prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => amplitude_half _)
  apply (pow_le_pow_left₀ (prod_nonneg (fun _ _ => sq_nonneg _)) b 2).trans
  rw [sq, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (decay_product (x a) h)
    (prod_nonneg (fun _ _ => by unfold decay; positivity))

end EveryGenus37.Bounds
