import Transfer.Reduction

open SystolicGrowth.Sewn Density
open scoped UpperHalfPlane
namespace Transfer

/-- The metric comparison needed from uniformization. The group is
the actual marked lattice for the output surface. Each of its elements
has a specified action on the native cover, with the same deck label
in the comparison of displacements. -/
structure Realization {g h : ℕ} {C : ℝ} {X : ClosedHyperbolicSurface h}
    (P : Twins X C g) where
  Y : Surface g
  M : Type
  [metric : MetricSpace M]
  simply : SimplyConnectedSpace M
  locally : LocallyPathConnectedSpace M
  π : M → P.GluedCarrier
  covering : IsCoveringMap π
  surj : Function.Surjective π
  native : NativeGeometry P π
  ρ : Y.Γ → M → M
  trans : ∀ x y, π y = π x → ∃ a, ρ a x = y
  one : ∀ y, ρ 1 y = y
  mul : ∀ a b y, ρ (a*b) y = ρ a (ρ b y)
  iso : ∀ a, Isometry (ρ a)
  proj : ∀ a y, π (ρ a y) = π y
  free : ∀ a, a ≠ 1 → ∀ y, ρ a y ≠ y
  comparison : ∀ (a : Y.Γ) (z : ℍ), ∃ y, dist y (ρ a y) ≤ dist z (a • z)

theorem TwoBudget.reserve {g : ℕ} (b : TwoBudget g) :
    12 * cutRadius (middleLength g) < lowerLength g ∧
    4 * cutRadius (middleLength g) < middleLength g / 2 := by
  have hs := b.embedded
  have hp := b.positive
  unfold lowerLength middleLength at *
  constructor <;> linarith

theorem fold_of_realization {g : ℕ} (b : TwoBudget g)
    (mid : Midpoint) (e : ℂ ≃ₜ ℍ)
    (push : ∀ {h : ℕ} (X : ClosedHyperbolicSurface h) (o : ℍ) (r : ℝ),
      0 < r → 4*r < X.systole → Push X o r)
    (realize : ∀ {h : ℕ} (X : Surface (h+1)) (P : TwoPrep g h X), Nonempty (Realization P)) :
    FoldBound g := by
  intro h _ X hX P
  obtain ⟨Q,o,hmatch⟩ := matched_pair P
  obtain ⟨W⟩ := realize X Q
  let := W.metric
  let := W.simply
  let := W.locally
  let C := halfShift g h
  let n := pairGenus h
  have ht : targetSystole C n = middleLength g/2 := shift_target _ _
  have hr : gluingRadius C n = cutRadius (middleLength g) := by
    rw [gluingRadius,ht,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cutRadius]
  have hp : 0 < gluingRadius C n := Q.radius_pos
  have hs : 12 * gluingRadius C n < (toChain X).systole := by
    rw [hr,sys_to]; exact b.reserve.1.trans_le hX
  have hs' : 4 * gluingRadius C n < (toChain X).systole := by linarith
  have hl : 4 * gluingRadius C n < targetSystole C n := by rw [ht,hr]; exact b.reserve.2
  obtain ⟨D⟩ := make_pinch Q hmatch hs'
  obtain ⟨F,f,hf,hπ,honto,heq⟩ := D.lift hmatch (push _ o _ hp hs') hs e
    (toChain X).orbitProjection_isCoveringMap W.π W.covering W.surj W.ρ W.trans
    W.one W.mul (fun a => (W.iso a).continuous) W.proj
  refine ⟨W.Y,f,honto,?_⟩
  intro a ha z hz
  obtain ⟨x,hx⟩ := W.comparison a z
  have hh : dist x (W.ρ a x) < 2 * targetSystole C n := by rw [ht]; linarith
  obtain ⟨hne,w,hw⟩ := W.native.displace mid D hs' hl W.covering.continuous F hf hπ
    _ (W.iso a) (W.free a ha) (W.proj a) _ (heq a) x hh
  refine ⟨hne,w,hw.trans (add_le_add hx ?_)⟩
  exact le_of_eq (congrArg (fun r : ℝ => 4*r) hr)

end Transfer
