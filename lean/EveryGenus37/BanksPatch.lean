import EveryGenus37.BanksDouble
import EveryGenus37.ConformalChange
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! Local data retained when shrinking the rectangular bank descriptions
to a disk atlas. Both sides of a bank use the same time and direction. -/

open Set Metric Density Topology Filter
open scoped Classical UpperHalfPlane
noncomputable section
namespace EveryGenus37.Banks
open Slit Conformal

structure Patch (Z : Type) [TopologicalSpace Z] where
  e : OpenPartialHomeomorph Z ℂ
  r : ℝ
  t : ℝ
  d : Bool
  m : ℕ
  small : 0 < r ∧ r < 1
  target : e.target = ball 0 r
  order : m = 1 ∨ m = 2

namespace Patch

variable {p q : ℕ} {ι Z : Type} [TopologicalSpace Z] {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L : ℝ} {hL : 0 < L}
    {ha : DisjointCuts (translates X a) L} {hb : DisjointCuts (translates Y b) L}
    {P Q : Patch Z} {z : ℂ} {w : Frames}

def point (P : Patch Z) (w : Frames) (z : ℂ) : ℍ := diskPoint w P.t P.d (z ^ P.m)

def Small (P : Patch Z) (L : ℝ) (w : Frames) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ P.r → nearCenter L w P.t P.d (z ^ P.m)

def Models (P : Patch Z) (proj : C(Sheet X a L,Z)) (w : Frames) (z : ℂ) : Prop :=
  ∃ x : Sheet X a L, proj x = P.e.symm z ∧ x.val.1 = P.point w z

def Outer (P : Patch Z) (proj : C(Sheet X a L,Z)) (w : Frames) : Prop :=
  P.m = 1 ∧ Develops proj P.e (ball 0 P.r) w P.t P.d P.m ∧ P.Small L w ∧
    ∀ z : ℂ, ‖z‖ ≤ P.r → P.point w z ∉ cuts (translates X a) L

def Across (P : Patch (Sewn hL ha hb)) (i : ι) : Prop :=
  P.t ∈ Icc 0 (L/2) ∧ (P.m = 2 → P.t = tip L P.d) ∧
    Develops (fromLeft hL ha hb) P.e (semi P.r true) (a i) P.t P.d P.m ∧
    Develops (fromRight hL ha hb) P.e (semi P.r false) (b i) P.t P.d P.m ∧
    P.Small L (a i) ∧ P.Small L (b i) ∧
    ∀ z ∈ P.e.target, z.im = 0 → P.e.symm z = seam hL ha hb i
      (signed L (if P.m = 2 ∧ z.re < 0 then !P.d else P.d) (axisTime P.t P.d (z ^ P.m)))

def Good (P : Patch (Sewn hL ha hb)) : Prop :=
  (∃ w, P.Outer (fromLeft hL ha hb) w) ∨ (∃ w, P.Outer (fromRight hL ha hb) w) ∨
    ∃ i, P.Across i

theorem mem (P : Patch Z) : z ∈ P.e.target ↔ ‖z‖ < P.r := by
  rw [P.target,mem_ball,dist_zero_right]

theorem unit (h : z ∈ P.e.target) : ‖z‖ < 1 := ((P.mem).mp h).trans P.small.2

theorem small_dist {L : ℝ} (hp : P.Small L w) (h : z ∈ P.e.target) :
    dist (P.point w z) (path w P.t) < L/16 := (hp _ ((P.mem).mp h).le).2

theorem small_pair {L : ℝ} (hp : P.Small L w) {u : ℂ}
    (h : z ∈ P.e.target) (k : u ∈ P.e.target) :
    dist (P.point w z) (P.point w u) < L/8 := by
  linarith [small_dist hp h,small_dist hp k,dist_triangle_right (P.point w z)
    (P.point w u) (path w P.t)]

theorem normalize (P : Patch Z) (w : Frames) (z : ℂ) :
    P.point w z = w • P.point 1 z := by
  unfold point diskPoint path
  split <;> rw [one_smul]

theorem models_of_develops {proj : C(Sheet X a L,Z)} {T : Set ℂ}
    (h : Develops proj P.e T w P.t P.d P.m) (hz : z ∈ T) : P.Models proj w z := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f ⟨z,hz⟩,hf ⟨z,hz⟩,he ⟨z,hz⟩⟩

theorem Outer.models {proj : C(Sheet X a L,Z)} (h : P.Outer proj w)
    (hz : z ∈ P.e.target) : P.Models proj w z :=
  models_of_develops h.2.1 (P.target ▸ hz)

theorem Models.mem {proj : C(Sheet X a L,Z)} (h : P.Models proj w z) :
    P.e.symm z ∈ range proj := by
  obtain ⟨x,hx,_⟩ := h
  exact ⟨x,hx⟩

theorem shrink {x : Z} (hs : x ∈ P.e.source) (h0 : P.e x = 0) {U : Set Z}
    (hu : U ∈ 𝓝 x) :
    ∃ Q : Patch Z, Q.e.source ⊆ U ∧ x ∈ Q.e.source ∧ Q.e x = 0 ∧
      Q.m = P.m ∧ Q.t = P.t ∧ Q.d = P.d ∧ Q.r ≤ P.r ∧
      (Q.e.symm : ℂ → Z) = P.e.symm := by
  have hz := P.e.map_source hs
  rw [h0] at hz
  have hU : P.e.symm ⁻¹' U ∈ 𝓝 (0:ℂ) := P.e.symm.continuousAt hz
    (by rw [← h0,P.e.left_inv hs]; exact hu)
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp hU
  let r := min δ P.r
  have hr : 0 < r := lt_min hδ P.small.1
  have hr' : r ≤ P.r := min_le_right _ _
  let e := (P.e.symm.restrOpen (ball 0 r) isOpen_ball).symm
  have htarget : e.target = ball 0 r := by
    change (P.e.symm.restrOpen (ball 0 r) isOpen_ball).source = _
    rw [OpenPartialHomeomorph.restrOpen_source,OpenPartialHomeomorph.symm_source,
      P.target,inter_eq_self_of_subset_right (ball_subset_ball hr')]
  let Q : Patch Z := ⟨e,r,P.t,P.d,P.m,⟨hr,hr'.trans_lt P.small.2⟩,htarget,P.order⟩
  refine ⟨Q,?_,?_,h0,rfl,rfl,rfl,hr',rfl⟩
  · intro y hy
    have h := Q.e.map_source hy
    rw [Q.target] at h
    have hy' : Q.e.symm (Q.e y) ∈ U := he (ball_subset_ball (min_le_left _ _) h)
    rwa [Q.e.left_inv hy] at hy'
  · have h' : (0 : ℂ) ∈ Q.e.target := Q.mem.mpr (by rw [norm_zero]; exact hr)
    have h'' : P.e.symm 0 ∈ Q.e.source := Q.e.map_target h'
    rwa [← h0,P.e.left_inv hs] at h''

theorem smaller_develops {proj : C(Sheet X a L,Z)} {T S : Set ℂ}
    (h : Develops proj P.e T w P.t P.d P.m)
    (hm : Q.m = P.m) (ht : Q.t = P.t) (hd : Q.d = P.d)
    (he : (Q.e.symm : ℂ → Z) = P.e.symm) (hsub : S ⊆ T) :
    Develops proj Q.e S w Q.t Q.d Q.m := by
  rw [hm,ht,hd]
  obtain ⟨f,hf,hg⟩ := h.mono hsub
  exact ⟨f,fun z => (hf z).trans (congrFun he z.val).symm,hg⟩

theorem smaller_small {L : ℝ} (h : P.Small L w)
    (hm : Q.m = P.m) (ht : Q.t = P.t) (hd : Q.d = P.d) (hr : Q.r ≤ P.r) :
    Q.Small L w := by
  intro z hz
  rw [hm,ht,hd]
  exact h z (hz.trans hr)

theorem Outer.smaller {proj : C(Sheet X a L,Z)} (h : P.Outer proj w)
    (hm : Q.m = P.m) (ht : Q.t = P.t) (hd : Q.d = P.d) (hr : Q.r ≤ P.r)
    (he : (Q.e.symm : ℂ → Z) = P.e.symm) : Q.Outer proj w := by
  refine ⟨hm.trans h.1,smaller_develops h.2.1 hm ht hd he (ball_subset_ball hr),
    smaller_small h.2.2.1 hm ht hd hr,?_⟩
  intro z hz
  rw [point,hm,ht,hd]
  exact h.2.2.2 z (hz.trans hr)

variable {P Q : Patch (Sewn hL ha hb)} {i : ι}

theorem Across.smaller (h : P.Across i)
    (hm : Q.m = P.m) (ht : Q.t = P.t) (hd : Q.d = P.d) (hr : Q.r ≤ P.r)
    (he : (Q.e.symm : ℂ → Sewn hL ha hb) = P.e.symm) : Q.Across i := by
  have hsub (u : Bool) : semi Q.r u ⊆ semi P.r u :=
    fun _ hz => ⟨ball_subset_ball hr hz.1,hz.2⟩
  refine ⟨ht.symm ▸ h.1,fun h2 => ht.trans ((h.2.1 (hm.symm.trans h2)).trans
    (congrArg (tip L) hd.symm)),smaller_develops h.2.2.1 hm ht hd he (hsub true),
    smaller_develops h.2.2.2.1 hm ht hd he (hsub false),
    smaller_small h.2.2.2.2.1 hm ht hd hr,smaller_small h.2.2.2.2.2.1 hm ht hd hr,?_⟩
  intro z hz hi
  rw [he,hm,ht,hd]
  exact h.2.2.2.2.2.2 z (P.mem.mpr ((Q.mem.mp hz).trans_le hr)) hi

theorem Good.shrink {x : Sewn hL ha hb} (h : P.Good) (hs : x ∈ P.e.source)
    (h0 : P.e x = 0) {U : Set (Sewn hL ha hb)} (hu : U ∈ 𝓝 x) :
    ∃ Q : Patch (Sewn hL ha hb), Q.e.source ⊆ U ∧ x ∈ Q.e.source ∧ Q.m = P.m ∧ Q.Good := by
  obtain ⟨Q,hq,hx,_,hm,ht,hd,hr,he⟩ := Patch.shrink hs h0 hu
  refine ⟨Q,hq,hx,hm,?_⟩
  rcases h with ⟨w,h⟩|⟨w,h⟩|⟨j,h⟩
  · exact Or.inl ⟨w,h.smaller hm ht hd hr he⟩
  · exact Or.inr (Or.inl ⟨w,h.smaller hm ht hd hr he⟩)
  · exact Or.inr (Or.inr ⟨j,h.smaller hm ht hd hr he⟩)

end Patch
end EveryGenus37.Banks
