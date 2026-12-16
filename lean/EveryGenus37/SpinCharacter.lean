import EveryGenus37.SpinSection
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Comparing two compatible choices of roots over a connected space.
No connectedness of individual chart overlaps is needed. -/
open Set Filter Topology
noncomputable section
namespace EveryGenus37.Spin.Squares
variable {B ι : Type} [TopologicalSpace B] (A : Squares B ι)

theorem unique_sign [ConnectedSpace B]
    {s t : ι → B → ℂ}
    (hs : ∀ i, ContinuousOn (s i) (A.U i))
    (ht : ∀ i, ContinuousOn (t i) (A.U i))
    (hsq : ∀ i x, x ∈ A.U i → s i x ^ 2 = t i x ^ 2)
    (hne : ∀ i x, x ∈ A.U i → t i x ≠ 0)
    (he : ∀ i j x, x ∈ A.U i → x ∈ A.U j → s i x * t j x = s j x * t i x) :
    (∀ i x, x ∈ A.U i → s i x = t i x) ∨ (∀ i x, x ∈ A.U i → s i x = -t i x) := by
  let q (x : B) : Signs :=
    ⟨s (A.idx x) x / t (A.idx x) x,by
      rw [div_pow,hsq _ _ (A.mem x),div_self (pow_ne_zero _ (hne _ _ (A.mem x)))]⟩
  have hq (i x) (hx : x ∈ A.U i) : (q x).val = s i x / t i x :=
    (div_eq_div_iff (hne _ _ (A.mem x)) (hne i x hx)).mpr (he _ _ _ (A.mem x) hx)
  have hc : Continuous q := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    apply continuous_iff_continuousAt.mpr
    intro x
    have h := (A.op _).mem_nhds (A.mem x)
    apply (((hs _).continuousAt h).div ((ht _).continuousAt h) (hne _ _ (A.mem x))).congr_of_eventuallyEq
    filter_upwards [h] with y hy using hq _ _ hy
  let : Finite Signs := signs_finite
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  have hf (i x) (hx : x ∈ A.U i) : s i x = (q b).val * t i x := by
    have h : q x = q b := (isPreconnected_range hc).subsingleton
      (mem_range_self x) (mem_range_self b)
    rw [← h,hq _ _ hx,div_mul_cancel₀ _ (hne _ _ hx)]
  rcases sq_eq_one_iff.mp (q b).property with h | h
  · exact Or.inl fun i x hx => by rw [hf i x hx,h,one_mul]
  · exact Or.inr fun i x hx => by rw [hf i x hx,h,neg_one_mul]

end EveryGenus37.Spin.Squares
