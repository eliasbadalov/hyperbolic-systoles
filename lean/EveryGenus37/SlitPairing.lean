import EveryGenus37.SlitProduct

/-!
Independent initial directions. Fixed-time radial laws suffice for the
product term. The optional two-grid estimate also removes the need for
a separate projected-tube area theorem, at a cost of one grid factor
only on the marginal terms.
-/

open MeasureTheory Set Real

namespace EveryGenus37.Slit

variable {X Y Ω Ψ : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace Ω] [MeasurableSpace Ψ]

/-- The direction sample at time t has the normalized hyperbolic
closed-ball estimate with constant A, typically π divided by area. -/
def BallLaw (μ : Measure Ω) (L : ℝ) (a : Ω → ℝ → X) (A : ℝ) : Prop :=
  ∀ u, ∀ t ∈ Icc 0 (L / 2),
    Measurable (fun x => dist u (a x t)) ∧ Radial μ (fun x => dist u (a x t)) A

variable {μ : Measure Ω} {ν : Measure Ψ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a : Ω → ℝ → X} {b : Ψ → ℝ → Y} {A B L : ℝ}

/-- Exact fixed-time taxicab estimate, obtained by integrating the
one-point marginal laws. -/
theorem joint_of_independent (hL : 0 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ua : BallLaw μ L a A) (ub : BallLaw ν L b B) :
    JointBound (μ.prod ν) L (fun p => a p.1) (fun p => b p.2)
      (A * B * (L + 2) * exp (L + 2)) := by
  intro u v t ht
  obtain ⟨ma, ra⟩ := ua u t ht
  obtain ⟨mb, rb⟩ := ub v t ht
  exact product_ball (by linarith) hA hB ma mb
    (fun _ => dist_nonneg) (fun _ => dist_nonneg) ra rb

/-- Exact C12 placement from marginal tube and ball estimates. -/
theorem independent_placement {T U : ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : Short (L / 2) a) (hb : Short (L / 2) b)
    (ta : TubeBound μ L a T) (tb : TubeBound ν L b U)
    (ua : BallLaw μ L a A) (ub : BallLaw ν L b B)
    (r : ℕ) (hr : r * (count (L / 2) * T + count (L / 2) * U +
      (count (L / 2) : ℝ) ^ 2 * (A * B * (L + 2) * exp (L + 2))) < 1) :
    ∃ f : Fin (r + 1) → Ω × Ψ,
      Pairwise fun i j => Separated L (fun p : Ω × Ψ => a p.1) (fun p => b p.2) (f i) (f j) := by
  refine placement (by linarith) (fun p => ha p.1) (fun p => hb p.2) ?_ ?_
    (joint_of_independent hL hA hB ua ub) r hr
  · intro p t ht
    refine (measureReal_mono (fun q h => show q ∈ ({x | a x t ∈ tube (a p.1) (L / 2) (L / 4 + 1 / 2)} ×ˢ
      (univ : Set Ψ)) from ⟨h, trivial⟩)).trans ?_
    rw [measureReal_prod_prod, probReal_univ, mul_one]
    exact ta _ _ ht
  · intro p t ht
    refine (measureReal_mono (fun q h => show q ∈ ((univ : Set Ω) ×ˢ
      {y | b y t ∈ tube (b p.2) (L / 2) (L / 4 + 1 / 2)}) from ⟨trivial, h⟩)).trans ?_
    rw [measureReal_prod_prod, probReal_univ, one_mul]
    exact tb _ _ ht

/-- A second grid costs no power of genus. It permits replacing the
hyperbolic tube-volume argument entirely by ball estimates. -/
theorem tube_of_balls (hL : 0 ≤ L) (hA : 0 ≤ A)
    (ha : Short (L / 2) a) (ua : BallLaw μ L a A) :
    TubeBound μ L a (count (L / 2) * (A * exp (L / 4 + 1))) := by
  intro x t ht
  let E (i : Fin (count (L / 2))) := {y | dist (a x (node i)) (a y t) ≤ L / 4 + 1}
  have sub : {y | a y t ∈ tube (a x) (L / 2) (L / 4 + 1 / 2)} ⊆ ⋃ i, E i := by
    rintro y ⟨s, hs, h⟩
    obtain ⟨i, hi⟩ := grid hs
    refine mem_iUnion.mpr ⟨i, ?_⟩
    have hd := (ha x _ (node_mem (hs.1.trans hs.2) i) s hs).trans hi
    exact (dist_triangle _ (a x s) _).trans (by linarith)
  refine (measureReal_mono sub).trans (union_bound E ?_)
  intro i
  exact ((ua (a x (node i)) t ht).2 _ (by linarith)).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hA)

noncomputable def budget (L A B : ℝ) : ℝ :=
  (count (L / 2) : ℝ) ^ 2 *
    (A * exp (L / 4 + 1) + B * exp (L / 4 + 1) + A * B * (L + 2) * exp (L + 2))

theorem placement_from_balls (hL : 0 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : Short (L / 2) a) (hb : Short (L / 2) b)
    (ua : BallLaw μ L a A) (ub : BallLaw ν L b B)
    (r : ℕ) (hr : r * budget L A B < 1) :
    ∃ f : Fin (r + 1) → Ω × Ψ,
      Pairwise fun i j => Separated L (fun p : Ω × Ψ => a p.1) (fun p => b p.2) (f i) (f j) := by
  apply independent_placement hL hA hB ha hb (tube_of_balls hL hA ha ua)
    (tube_of_balls hL hB hb ub) ua ub r
  convert hr using 1
  unfold budget
  ring

end EveryGenus37.Slit

