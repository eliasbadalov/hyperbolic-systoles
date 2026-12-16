import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-!
The greedy placement and discretization in C12. The outer-measure argument
does not require measurability of a bad event quantified over a continuum.
The time variable of a directed path is used only on [0, L/2].
-/

open MeasureTheory Set

namespace EveryGenus37.Slit

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A finite collection of possibly nonmeasurable events. -/
theorem union_bound [IsFiniteMeasure μ] {n : ℕ} (E : Fin n → Set Ω) {p : ℝ}
    (h : ∀ i, μ.real (E i) ≤ p) :
    μ.real (⋃ i, E i) ≤ n * p := by
  refine (measureReal_iUnion_fintype_le E).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, p := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

/-- Induction uses the number of *previous* labels. A bound on r prior
labels yields r+1 paths even at r=0. -/
theorem greedy [IsProbabilityMeasure μ] (R : Ω → Ω → Prop)
    (hsym : ∀ x y, R x y → R y x) {p : ℝ} (hp : 0 ≤ p)
    (hbad : ∀ x, μ.real {y | ¬ R x y} ≤ p)
    (r : ℕ) (hr : r * p < 1) :
    ∃ f : Fin (r + 1) → Ω, Pairwise fun i j => R (f i) (f j) := by
  induction r with
  | zero =>
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    exact ⟨fun _ => x, fun _ _ h => (h (by omega)).elim⟩
  | succ r ih =>
    obtain ⟨f, hf⟩ := ih (by push_cast at hr; linarith)
    let E (i : Fin (r + 1)) := {y | ¬ R (f i) y}
    have huv : μ.real (⋃ i, E i) < 1 :=
      (union_bound E (fun i => hbad (f i))).trans_lt hr
    obtain ⟨x, hx⟩ : ∃ x, x ∉ ⋃ i, E i := by
      by_contra! h
      rw [show (⋃ i, E i) = univ from eq_univ_of_forall h, probReal_univ] at huv
      exact lt_irrefl _ huv
    have hnew : ∀ i, R (f i) x := by
      intro i
      by_contra h
      exact hx (mem_iUnion.mpr ⟨i, h⟩)
    refine ⟨Fin.cons x f, ?_⟩
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · simpa only [Fin.cons_zero, Fin.cons_succ] using hsym _ _ (hnew _)
    · simpa only [Fin.cons_zero, Fin.cons_succ] using hnew _
    · simpa only [Fin.cons_succ] using hf (fun h => hij (congrArg Fin.succ h))

end Probability

noncomputable def count (ℓ : ℝ) : ℕ := ⌈ℓ⌉₊ + 1

noncomputable def node {ℓ : ℝ} (i : Fin (count ℓ)) : ℝ := min (i.val : ℝ) ℓ

theorem node_mem {ℓ : ℝ} (h : 0 ≤ ℓ) (i : Fin (count ℓ)) : node i ∈ Icc 0 ℓ :=
  ⟨le_min (Nat.cast_nonneg _) h, min_le_right _ _⟩

theorem grid {ℓ t : ℝ} (ht : t ∈ Icc 0 ℓ) :
    ∃ i : Fin (count ℓ), |node i - t| ≤ 1 / 2 := by
  have h : 0 ≤ t + 1 / 2 := by linarith [ht.1]
  have he : t ≤ (⌈ℓ⌉₊ : ℝ) := ht.2.trans (Nat.le_ceil _)
  have hlt : ⌊t + 1 / 2⌋₊ < count ℓ := by
    rw [count, Nat.floor_lt h, Nat.cast_add, Nat.cast_one]
    linarith
  refine ⟨⟨_, hlt⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [le_sub_iff_add_le]
    exact le_min (by linarith [Nat.lt_floor_add_one (t + 1 / 2)]) (by linarith [ht.2])
  · rw [sub_le_iff_le_add]
    exact (min_le_left _ _).trans (by linarith [Nat.floor_le h])

variable {X Y Ω : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Unit-speed arcs satisfy this bound, even without minimizing globally. -/
def Short (ℓ : ℝ) (a : Ω → ℝ → X) : Prop :=
  ∀ x, ∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ, dist (a x s) (a x t) ≤ |s - t|

def tube (a : ℝ → X) (ℓ r : ℝ) : Set X :=
  {p | ∃ t ∈ Icc 0 ℓ, dist (a t) p ≤ r}

/-- The same two parameters are used on both cores. -/
def Separated (L : ℝ) (a : Ω → ℝ → X) (b : Ω → ℝ → Y) (x y : Ω) : Prop :=
  ∀ s ∈ Icc 0 (L / 2), ∀ t ∈ Icc 0 (L / 2),
    L / 4 < dist (a x s) (a y t) ∧ L / 4 < dist (b x s) (b y t) ∧
    L < dist (a x s) (a y t) + dist (b x s) (b y t)

theorem Separated.symm {L : ℝ} {a : Ω → ℝ → X} {b : Ω → ℝ → Y} {x y : Ω}
    (h : Separated L a b x y) : Separated L a b y x := by
  intro s hs t ht
  rw [dist_comm (a y s), dist_comm (b y s)]
  exact h t ht s hs

variable {L : ℝ} {a : Ω → ℝ → X} {b : Ω → ℝ → Y}

def sideEvents (L : ℝ) (a : Ω → ℝ → X) (x : Ω) : Set Ω :=
  ⋃ j : Fin (count (L / 2)), {y | a y (node j) ∈ tube (a x) (L / 2) (L / 4 + 1 / 2)}

def jointEvents (L : ℝ) (a : Ω → ℝ → X) (b : Ω → ℝ → Y) (x : Ω) : Set Ω :=
  ⋃ i : Fin (count (L / 2)), ⋃ j : Fin (count (L / 2)),
    {y | dist (a x (node i)) (a y (node j)) +
         dist (b x (node i)) (b y (node j)) ≤ L + 2}

private theorem side_safe (ha : Short (L / 2) a) {x y : Ω} (hy : y ∉ sideEvents L a x)
    {s t : ℝ} (hs : s ∈ Icc 0 (L / 2)) (ht : t ∈ Icc 0 (L / 2)) :
    L / 4 < dist (a x s) (a y t) := by
  obtain ⟨j, hj⟩ := grid ht
  by_contra! h
  refine hy (mem_iUnion.mpr ⟨j, s, hs, ?_⟩)
  have hj' := (ha y _ (node_mem (ht.1.trans ht.2) j) t ht).trans hj
  rw [dist_comm] at hj'
  exact (dist_triangle _ _ _).trans (add_le_add h hj')

private theorem two_roundings (ha : Short (L / 2) a) (x y : Ω)
    {s t : ℝ} (hs : s ∈ Icc 0 (L / 2)) (ht : t ∈ Icc 0 (L / 2))
    {i j : Fin (count (L / 2))} (hi : |node i - s| ≤ 1 / 2) (hj : |node j - t| ≤ 1 / 2) :
    dist (a x (node i)) (a y (node j)) ≤ dist (a x s) (a y t) + 1 := by
  have hL := hs.1.trans hs.2
  have hi' := (ha x _ (node_mem hL i) s hs).trans hi
  have hj' := (ha y _ (node_mem hL j) t ht).trans hj
  rw [dist_comm] at hi' hj'
  exact (dist_triangle4_left _ _ _ _).trans (add_le_add le_rfl (by linarith))

theorem cover (ha : Short (L / 2) a) (hb : Short (L / 2) b) (x : Ω) :
    {y | ¬ Separated L a b x y} ⊆
    (sideEvents L a x ∪ sideEvents L b x) ∪ jointEvents L a b x := by
  intro y h
  by_contra hy
  apply h
  intro s hs t ht
  refine ⟨side_safe ha (fun e => hy (.inl (.inl e))) hs ht,
    side_safe hb (fun e => hy (.inl (.inr e))) hs ht, ?_⟩
  obtain ⟨i, hi⟩ := grid hs
  obtain ⟨j, hj⟩ := grid ht
  by_contra! hsum
  refine hy (.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩))
  change dist (a x (node i)) (a y (node j)) + dist (b x (node i)) (b y (node j)) ≤ L + 2
  linarith [two_roundings ha x y hs ht hi hj, two_roundings hb x y hs ht hi hj]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A single fixed-time marginal estimate. -/
def TubeBound (μ : Measure Ω) (L : ℝ) (a : Ω → ℝ → X) (A : ℝ) : Prop :=
  ∀ x, ∀ t ∈ Icc 0 (L / 2),
    μ.real {y | a y t ∈ tube (a x) (L / 2) (L / 4 + 1 / 2)} ≤ A

/-- A single fixed-time estimate in the taxicab metric. -/
def JointBound (μ : Measure Ω) (L : ℝ) (a : Ω → ℝ → X) (b : Ω → ℝ → Y) (P : ℝ) : Prop :=
  ∀ u v, ∀ t ∈ Icc 0 (L / 2),
    μ.real {y | dist u (a y t) + dist v (b y t) ≤ L + 2} ≤ P

private theorem side_probability {A : ℝ} (hL : 0 ≤ L / 2) (h : TubeBound μ L a A) (x : Ω) :
    μ.real (sideEvents L a x) ≤ count (L / 2) * A :=
  union_bound _ fun i => h x _ (node_mem hL i)

theorem bad_probability {A B P : ℝ} (hL : 0 ≤ L / 2)
    (ha : Short (L / 2) a) (hb : Short (L / 2) b)
    (ta : TubeBound μ L a A) (tb : TubeBound μ L b B) (p : JointBound μ L a b P)
    (x : Ω) :
    μ.real {y | ¬ Separated L a b x y} ≤
    count (L / 2) * A + count (L / 2) * B + (count (L / 2) : ℝ) ^ 2 * P := by
  refine (measureReal_mono (cover ha hb x)).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add ((measureReal_union_le _ _).trans
    (add_le_add (side_probability hL ta x) (side_probability hL tb x))) ?_
  rw [sq, mul_assoc]
  exact union_bound _ fun i => union_bound _ fun j =>
    p (a x (node i)) (b x (node i)) _ (node_mem hL j)

/-- Arbitrarily many labels subject to the one-old-pair union bound.
The output inequalities hold for all real parameters, including endpoints. -/
theorem placement {A B P : ℝ} (hL : 0 ≤ L / 2)
    (ha : Short (L / 2) a) (hb : Short (L / 2) b)
    (ta : TubeBound μ L a A) (tb : TubeBound μ L b B) (p : JointBound μ L a b P)
    (r : ℕ) (hr : r * (count (L / 2) * A + count (L / 2) * B +
      (count (L / 2) : ℝ) ^ 2 * P) < 1) :
    ∃ f : Fin (r + 1) → Ω, Pairwise fun i j => Separated L a b (f i) (f j) := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  have h := bad_probability hL ha hb ta tb p
  exact greedy _ (fun _ _ => Separated.symm) (measureReal_nonneg.trans (h x)) h r hr

end EveryGenus37.Slit

