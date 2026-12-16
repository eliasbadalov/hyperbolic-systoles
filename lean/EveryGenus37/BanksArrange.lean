import EveryGenus37.BanksOverlap
import EveryGenus37.ConformalCharts

/-! One chart per endpoint. All other charts are shrunk inside the
open complement of the closed half-radius disks around the endpoints. -/

open Set Metric Density Topology Filter
open scoped Classical UpperHalfPlane
noncomputable section
namespace EveryGenus37.Banks.Patch
open Slit Conformal

variable {p q : ℕ} {ι Z : Type} [TopologicalSpace Z] {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L : ℝ} {hL : 0 < L}
    {ha : DisjointCuts (translates X a) L} {hb : DisjointCuts (translates Y b) L}

def core (P : Patch Z) := P.e.symm '' closedBall (0:ℂ) (P.r/2)

theorem core_target (P : Patch Z) : closedBall (0:ℂ) (P.r/2) ⊆ P.e.target := by
  rw [P.target]
  exact closedBall_subset_ball (half_lt_self P.small.1)

theorem core_source (P : Patch Z) : P.core ⊆ P.e.source := by
  rintro _ ⟨z,hz,rfl⟩
  exact P.e.map_target (P.core_target hz)

theorem core_closed [T2Space Z] (P : Patch Z) : IsClosed P.core :=
  ((isCompact_closedBall _ _).image_of_continuousOn
    (P.e.symm.continuousOn.mono P.core_target)).isClosed

theorem mem_core {P : Patch Z} {x : Z} (h : x ∈ P.e.source) (h0 : P.e x = 0) :
    x ∈ P.core :=
  ⟨P.e x,by rw [h0]; exact mem_closedBall_self (half_pos P.small.1).le,P.e.left_inv h⟩

theorem Meets.of_mem {P Q : Patch Z} {x : Z} (hp : x ∈ P.e.source) (hq : x ∈ Q.e.source) :
    P.Meets Q (P.e x) (Q.e x) :=
  ⟨P.e.map_source hp,Q.e.map_source hq,(P.e.left_inv hp).trans (Q.e.left_inv hq).symm⟩

theorem core_avoid {P Q : Patch Z} (h : Disjoint P.core Q.e.source)
    {z v : ℂ} (hm : P.Meets Q z v) : P.r/2 < ‖z‖ := by
  by_contra! hn
  exact disjoint_left.mp h ⟨z,by rw [mem_closedBall,dist_zero_right]; exact hn,hm.2.2⟩
    (Q.e.map_target hm.2.1)

theorem arrange_abstract {κ : Type} (F : κ → Patch (Sewn hL ha hb))
    (hX : L ≤ sys X) (hY : L ≤ sys Y)
    (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L)
    (hg : ∀ i, (F i).Good)
    (hc : ∀ x, ∃ i, x ∈ (F i).e.source)
    (hd : ∀ i j, i ≠ j → (F i).m = 2 → Disjoint (F i).core (F j).e.source) :
    ∃ C : Charts (Sewn hL ha hb) κ, ∀ i, C.chart i = (F i).e ∧
      C.order i = (F i).m ∧ C.radius i = (F i).r := by
  let C : Charts (Sewn hL ha hb) κ := {
    chart := fun i => (F i).e
    order := fun i => (F i).m
    radius := fun i => (F i).r
    cover := hc
    orders := fun i => (F i).order
    small := fun i => (F i).small
    target := fun i => (F i).target
    away := fun i j ne _ h hi => core_avoid (hd i j ne hi)
      (meets_of_transition (P := F i) (Q := F j) h)
    transition := by
      intro i j ne z h
      apply (hg i).transition (hg j) hX hY sa sb h
      rcases (F j).order with hj|hj
      · exact Or.inl hj
      · refine Or.inr ?_
        have hk := core_avoid (hd j i ne.symm hj)
          (meets_of_transition (P := F i) (Q := F j) h).symm
        exact norm_pos_iff.mp ((half_pos (F j).small.1).trans hk) }
  exact ⟨C,fun _ => ⟨rfl,rfl,rfl⟩⟩

def Centers (hL : 0 < L) (ha : DisjointCuts (translates X a) L)
    (hb : DisjointCuts (translates Y b) L) (k : ι × Bool) :=
  seam hL ha hb k.1 (tip L k.2 : AddCircle L)

def Realized {κ : Type} (C : Charts (Sewn hL ha hb) κ) : Prop :=
  (∀ j, ∃ P : Patch (Sewn hL ha hb), P.Good ∧ C.chart j = P.e ∧
    C.order j = P.m ∧ C.radius j = P.r) ∧
  ∀ k : ι × Bool, ∃ j, C.order j = 2 ∧ Centers hL ha hb k ∈ (C.chart j).source ∧
    C.chart j (Centers hL ha hb k) = 0

theorem arrange [Finite ι] (hX : L ≤ sys X) (hY : L ≤ sys Y)
    (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L)
    (A : ι × Bool → Patch (Sewn hL ha hb))
    (hA : ∀ k, (A k).Across k.1 ∧ (A k).d = k.2 ∧ (A k).m = 2 ∧
      Centers hL ha hb k ∈ (A k).e.source ∧ (A k).e (Centers hL ha hb k) = 0)
    (hB : ∀ x : Sewn hL ha hb, x ∉ range (Centers hL ha hb) →
      ∃ P : Patch (Sewn hL ha hb), P.Good ∧ P.m = 1 ∧ x ∈ P.e.source ∧ P.e x = 0) :
    ∃ (J : Type) (C : Charts (Sewn hL ha hb) J) (tips : Finset J),
      (∀ j, j ∈ tips ↔ C.order j = 2) ∧ tips.card = 2 * Nat.card ι ∧
      (↑tips : Set J).PairwiseDisjoint (fun j => (C.chart j).source) ∧ Realized C := by
  let : T2Space (Sewn hL ha hb) := sewn_t2 hL ha hb
  let : Fintype ι := Fintype.ofFinite ι
  have dis (k l : ι × Bool) (hne : k ≠ l) : Disjoint (A k).e.source (A l).e.source := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨he,hd⟩ := (hA k).1.tips (hA l).1 sa sb
      (Meets.of_mem (P := A k) (Q := A l) hx hy) (hA k).2.2.1 (hA l).2.2.1
    exact hne (Prod.ext he ((hA k).2.1.symm.trans (hd.trans (hA l).2.1)))
  let U := (⋃ k, (A k).core)ᶜ
  have hu : IsOpen U := (isClosed_iUnion_of_finite (fun k => (A k).core_closed)).isOpen_compl
  have hb' (x : U) : ∃ P : Patch (Sewn hL ha hb), P.Good ∧ P.m = 1 ∧
      P.e.source ⊆ U ∧ x.val ∈ P.e.source := by
    have hxo : x.val ∉ range (Centers hL ha hb) := by
      rintro ⟨k,hk⟩
      exact x.property (mem_iUnion.mpr ⟨k,hk ▸ mem_core (P := A k)
        (hA k).2.2.2.1 (hA k).2.2.2.2⟩)
    obtain ⟨P,hp,hm,hx,h0⟩ := hB x.val hxo
    obtain ⟨Q,hq,hx',he,hg⟩ := hp.shrink hx h0 (hu.mem_nhds x.property)
    exact ⟨Q,hg,he.trans hm,hq,hx'⟩
  choose B good one sub covers using hb'
  let J := (ι × Bool) ⊕ U
  let F : J → Patch (Sewn hL ha hb) := Sum.elim A B
  have hg (j : J) : (F j).Good := by
    cases j with
    | inl k => exact Or.inr (Or.inr ⟨k.1,(hA k).1⟩)
    | inr x => exact good x
  have hc (x : Sewn hL ha hb) : ∃ j, x ∈ (F j).e.source := by
    by_cases hx : x ∈ U
    · exact ⟨Sum.inr ⟨x,hx⟩,covers ⟨x,hx⟩⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp (not_not.mp hx)
    exact ⟨Sum.inl k,(A k).core_source hk⟩
  have hd (i j : J) (hne : i ≠ j) (hi : (F i).m = 2) : Disjoint (F i).core (F j).e.source := by
    rcases i with k|x
    · rcases j with l|y
      · exact (dis k l (fun e => hne (congrArg Sum.inl e))).mono_left (A k).core_source
      · exact disjoint_left.mpr fun _ hx hy => sub y hy (mem_iUnion.mpr ⟨k,hx⟩)
    · exact ((by decide : (1:ℕ) ≠ 2) ((one x).symm.trans hi)).elim
  obtain ⟨C,hC⟩ := arrange_abstract F hX hY sa sb hg hc hd
  let tips := (Finset.univ : Finset (ι × Bool)).image (Sum.inl : ι × Bool → J)
  have hmem (j : J) : j ∈ tips ↔ ∃ k, Sum.inl k = j := by
    simp [tips]
  refine ⟨J,C,tips,?_,?_,?_,⟨fun j => ⟨F j,hg j,hC j⟩,?_⟩⟩
  · intro j
    rw [hmem,(hC j).2.1]
    rcases j with k|x
    · exact iff_of_true ⟨k,rfl⟩ (hA k).2.2.1
    · exact iff_of_false (by simp) (fun e => (by decide : (1:ℕ) ≠ 2) ((one x).symm.trans e))
  · unfold tips
    rw [Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_univ,
      Fintype.card_prod,Fintype.card_bool,Nat.card_eq_fintype_card,mul_comm]
  · intro i hi j hj hne
    obtain ⟨k,rfl⟩ := (hmem i).mp hi
    obtain ⟨l,rfl⟩ := (hmem j).mp hj
    change Disjoint (C.chart (Sum.inl k)).source (C.chart (Sum.inl l)).source
    rw [(hC _).1,(hC _).1]
    exact dis k l (fun e => hne (congrArg Sum.inl e))

  · intro k
    refine ⟨Sum.inl k,?_⟩
    rw [(hC _).1,(hC _).2.1]
    exact (hA k).2.2

end EveryGenus37.Banks.Patch
