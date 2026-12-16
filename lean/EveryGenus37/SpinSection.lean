import EveryGenus37.SpinLocal

open Set Filter Topology
noncomputable section
namespace EveryGenus37.Spin.Squares
variable {B ι : Type} [TopologicalSpace B] (A : Squares B ι)

theorem section_exists [SimplyConnectedSpace B] [LocallyPathConnectedSpace B] :
    ∃ a : B → Signs, ∀ x, ContinuousOn (fun y => A.sign y x y (a y)) (A.V x) := by
  let : Finite Signs := signs_finite
  let : DiscreteTopology Signs := inferInstance
  have hc : IsCoveringMap A.core.proj := FiberBundle.isCoveringMap
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  let t : A.core.TotalSpace := ⟨b,show Signs from ⟨1,one_pow _⟩⟩
  obtain ⟨f,⟨_,hf⟩,_⟩ := hc.existsUnique_continuousMap_lifts (ContinuousMap.id B) b t rfl
  have hp (y : B) : (f y).1 = y := congrFun hf y
  refine ⟨fun y => (show Signs from (f y).2),fun x => ?_⟩
  have hm : MapsTo f (A.V x) (A.core.localTriv x).source := by
    intro y hy
    change (f y).1 ∈ A.V x
    rwa [hp]
  have h := ((A.core.localTriv x).continuousOn.comp f.continuous.continuousOn hm).snd
  apply h.congr
  intro y _
  change A.sign y x y _ = A.sign (f y).1 x (f y).1 _
  rw [hp]

theorem roots [SimplyConnectedSpace B] [LocallyPathConnectedSpace B] :
    ∃ s : ι → B → ℂ, (∀ i, ContinuousOn (s i) (A.U i)) ∧
      (∀ i y, y ∈ A.U i → s i y ^ 2 = A.d i y) ∧
      ∀ i j y, y ∈ A.U i → y ∈ A.U j → A.c i j y * s i y = s j y := by
  obtain ⟨a,ha⟩ := A.section_exists
  let s (i : ι) (y : B) := A.c (A.idx y) i y * (A.r y y * (a y).val)
  refine ⟨s,?_,?_,?_⟩
  · intro i x hx
    have hx' := (A.opV x).mem_nhds (A.memV x)
    have h := ((A.change (A.idx x) i).continuousAt
      (inter_mem ((A.op _).mem_nhds (A.mem x)) ((A.op _).mem_nhds hx))).mul
        (((A.rc x).continuousAt hx').mul (continuous_subtype_val.continuousAt.comp
          ((ha x).continuousAt hx')))
    apply ContinuousAt.continuousWithinAt
    apply h.congr_of_eventuallyEq
    filter_upwards [hx',(A.op _).mem_nhds hx] with y hy hi
    symm
    change A.c (A.idx x) i y * (A.r x y * (A.sign y x y (a y)).val) = s i y
    unfold s
    rw [A.val_sign ⟨A.memV y,hy⟩,mult,← A.cocycle _ _ _ _ (A.mem y) hy.1 hi]
    have hne := A.rnz hy
    field_simp
  · intro i y hy
    unfold s
    rw [mul_pow,mul_pow,(a y).property,mul_one,A.rsq,A.square _ _ _ (A.mem y) hy]
  · intro i j y hi hj
    unfold s
    rw [← mul_assoc,A.cocycle _ _ _ _ (A.mem y) hi hj]

end EveryGenus37.Spin.Squares
