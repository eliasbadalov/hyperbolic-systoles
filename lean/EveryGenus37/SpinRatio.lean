import EveryGenus37.SpinLinks
import EveryGenus37.SlitRootModel

/-! Square roots of transition derivatives in normalized coordinates.
Cancellation through an intermediate chart is literal cancellation of
its signed square root, including on a bank. -/
open Set Metric Density Topology Filter
open scoped Classical UpperHalfPlane
noncomputable section
namespace EveryGenus37.Banks.Patch
open Slit Conformal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {p q : ℕ} {ι : Type} {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L : ℝ} {hL : 0 < L}
    {ha : DisjointCuts (translates X a) L} {hb : DisjointCuts (translates Y b) L}
    {P Q R : Patch (Sewn hL ha hb)} {z v : ℂ}

open SystolicGrowth.Sewn

def root (P : Patch (Sewn hL ha hb)) (d : Bool) (z : ℂ) :=
  modelRoot 1 P.t P.d P.m d z

def ratio (P Q : Patch (Sewn hL ha hb)) (g : Frames) (d : Bool) (x : Sewn hL ha hb) :=
  P.root d (P.e x) / (halfPlaneSpinDenominator g (P.point 1 (P.e x)) * Q.root d (Q.e x))

theorem root_ne (d : Bool) (hz : z ∈ P.e.target) (h : P.m = 1 ∨ z ≠ 0) :
    P.root d z ≠ 0 := modelRoot_ne _ _ _ _ _ P.order (unit hz) h

theorem root_cont (d : Bool) {x : Sewn hL ha hb} (hx : x ∈ P.e.source) :
    ContinuousAt (fun x => P.root d (P.e x)) x := by
  have h : P.e x ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right]
    exact unit (P.e.map_source hx)
  exact ((modelRoot_continuous 1 P.t P.d P.m d P.order).continuousAt
    (isOpen_ball.mem_nhds h)).comp (P.e.continuousAt hx)

def Compatible (P : Patch (Sewn hL ha hb)) (d : Bool) (z : ℂ) : Prop :=
  P.m = 1 ∨ (if d then 0 ≤ z.im else z.im ≤ 0)

theorem root_deriv {d : Bool} (hz : z ∈ P.e.target) (h : P.Compatible d z) :
    HasDerivAt (fun w : ℂ => (P.point 1 w : ℂ)) (P.root d z ^ 2) z := by
  obtain ⟨u,hu,_⟩ := development 1 P.t P.d P.order (unit hz)
  have hs : modelRoot 1 P.t P.d P.m d z ^ 2 =
      deriv (fun w : ℂ => (diskPoint 1 P.t P.d (w^P.m) : ℂ)) z := by
    rcases h with he|hi
    · rw [he]
      exact modelRoot_sq_of_one _ _ _ _ (unit hz)
    exact modelRoot_sq _ _ _ _ _ P.order (unit hz) hi
  rw [root,hs,hu.deriv]
  exact hu

variable {x : Sewn hL ha hb} {g k t : Frames}

theorem ratio_cont (g : Frames) (d : Bool) (hx : x ∈ P.e.source) (hy : x ∈ Q.e.source)
    (h : Q.m = 1 ∨ Q.e x ≠ 0) : ContinuousAt (P.ratio Q g d) x := by
  obtain ⟨u,hu,_⟩ := development 1 P.t P.d P.order (unit (P.e.map_source hx))
  have hm : ContinuousAt (fun y => (P.point 1 (P.e y) : ℂ)) x :=
    hu.continuousAt.comp (P.e.continuousAt hx)
  have hc : ContinuousAt (fun y => halfPlaneSpinDenominator g (P.point 1 (P.e y))) x :=
    (continuousAt_const.mul hm).add continuousAt_const
  exact (root_cont d hx).div (hc.mul (root_cont d hy))
    (mul_ne_zero (halfPlaneSpinDenominator_ne_zero _ _) (root_ne _ (Q.e.map_source hy) h))

theorem ratio_deriv (ha' : P.Aligned Q g) {d : Bool} (hx : x ∈ P.e.source) (hy : x ∈ Q.e.source)
    (hp : P.Compatible d (P.e x)) (hq : Q.Compatible d (Q.e x))
    (h : Q.m = 1 ∨ Q.e x ≠ 0) :
    HasDerivAt (P.e.symm.trans Q.e) (P.ratio Q g d x ^ 2) (P.e x) := by
  let f := P.e.symm.trans Q.e
  have hm : P.e x ∈ f.source := ⟨P.e.map_source hx,by
    change P.e.symm (P.e x) ∈ Q.e.source
    rwa [P.e.left_inv hx]⟩
  have he : f (P.e x) = Q.e x := by
    simp only [f,OpenPartialHomeomorph.trans_apply,P.e.left_inv hx]
  have hd := (gluingDeckComplex_hasDerivAt g (P.point 1 (P.e x)).im_pos).comp (P.e x)
    (root_deriv (P.e.map_source hx) hp)
  have hg : HasDerivAt (fun w : ℂ => (Q.point 1 w : ℂ)) (Q.root d (Q.e x) ^ 2) (f (P.e x)) :=
    by rw [he]; exact root_deriv (Q.e.map_source hy) hq
  have hh := HasDerivAt.of_comp_left (f.continuousAt hm) hg hd
    (pow_ne_zero _ (root_ne _ (Q.e.map_source hy) h)) (by
      filter_upwards [f.open_source.mem_nhds hm] with y hy'
      simp only [Function.comp_apply,gluingDeckComplex_coe]
      exact congrArg UpperHalfPlane.coe (ha' _ _ (meets_of_transition hy')))
  apply hh.congr_deriv
  unfold ratio halfPlaneSpinDenominator gluingDeckComplexDeriv
  rw [div_pow,mul_pow,div_mul_eq_mul_div,one_mul,div_div]

theorem ratio_triple (d : Bool) (hg : P.Aligned Q g) (he : k * g = t)
    (hx : x ∈ P.e.source) (hy : x ∈ Q.e.source) (h : Q.m = 1 ∨ Q.e x ≠ 0) :
    Q.ratio R k d x * P.ratio Q g d x = P.ratio R t d x := by
  have hm : P.Meets Q (P.e x) (Q.e x) :=
    ⟨P.e.map_source hx,Q.e.map_source hy,(P.e.left_inv hx).trans (Q.e.left_inv hy).symm⟩
  have hn := root_ne d (Q.e.map_source hy) h
  unfold ratio
  rw [← he,halfPlaneSpinDenominator_mul,← hg _ _ hm]
  rw [div_mul_div_comm]
  conv_lhs =>
    arg 2
    rw [show ∀ a b c d : ℂ, a * b * (c * d) = d * (a * c * b) by intros; ring]
  rw [mul_div_mul_left _ _ hn]

theorem ratio_id (d : Bool) (hx : x ∈ P.e.source) (h : P.m = 1 ∨ P.e x ≠ 0) :
    P.ratio P 1 d x = 1 := by
  rw [ratio,halfPlaneSpinDenominator_one,one_mul,div_self (root_ne d (P.e.map_source hx) h)]

end EveryGenus37.Banks.Patch
