import EveryGenus37.BanksArrange
import EveryGenus37.BanksRegular
import EveryGenus37.BanksOuter

/-! The conformal charts on the actual doubled-bank quotient, with
exactly two distinguished charts for every slit. -/

open Set Metric Density Topology Filter
open scoped Classical UpperHalfPlane
noncomputable section
namespace EveryGenus37.Banks.Patch
open Slit Conformal

variable {p q : ℕ} {ι Z : Type} [TopologicalSpace Z] {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L : ℝ} {hL : 0 < L}
    {ha : DisjointCuts (translates X a) L} {hb : DisjointCuts (translates Y b) L}

theorem slit_cases (hL : 0 < L) (u : AddCircle L) :
    (∃ d, u = (tip L d : AddCircle L)) ∨
      ∃ d t, t ∈ Ioo 0 (L/2) ∧ u = signed L d t := by
  have hs : ‖u‖ ∈ Icc 0 (L/2) := ⟨norm_nonneg _,by
    simpa only [abs_of_pos hL] using AddCircle.norm_le_half_period L (x := u) hL.ne'⟩
  have hh : ∃ d, u = signed L d ‖u‖ := by
    rcases circle_cases hL u with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨d,hd⟩ := hh
  by_cases hi : ‖u‖ ∈ Ioo 0 (L/2)
  · exact Or.inr ⟨d,_,hi,hd⟩
  have hv : ∃ c, ‖u‖ = tip L c := by
    rcases hs.1.eq_or_lt with h|h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,hs.2.eq_or_lt.resolve_right (fun h' => hi ⟨h,h'⟩)⟩
  obtain ⟨c,hc⟩ := hv
  refine Or.inl ⟨c,hd.trans ?_⟩
  rw [hc]
  cases d
  · exact (tip_coincidence L c).symm
  · rfl

theorem outer_patch [T2Space Z] (hL : 0 < L) (hX : L ≤ sys X)
    (sa : Spaced (translates X a) L) (proj : C(Sheet X a L,Z)) (x : Sheet X a L)
    (hx : x.val.1 ∉ cuts (translates X a) L)
    (hn : ∀ U : Set Z, proj ⁻¹' U ∈ 𝓝 x → U ∈ 𝓝 (proj x))
    (he : ∀ y z, proj y = proj z → down X a L y = down X a L z) :
    ∃ (P : Patch Z) (w : Frames), P.Outer proj w ∧ P.m = 1 ∧
      proj x ∈ P.e.source ∧ P.e (proj x) = 0 := by
  obtain ⟨e,r,w,hr,hs,het,hx',h0,hd,h⟩ := outside_chart hL hX sa proj x hx hn he
  let P : Patch Z := ⟨e,r,0,false,1,⟨hr,hs⟩,het,Or.inl rfl⟩
  refine ⟨P,w,⟨rfl,hd,?_,?_⟩,rfl,hx',h0⟩
  · intro z hz
    change nearCenter L w 0 false (z ^ 1)
    rw [pow_one]
    exact (h z hz).1
  · intro z hz
    change diskPoint w 0 false (z ^ 1) ∉ cuts (translates X a) L
    rw [pow_one]
    exact (h z hz).2

variable [Finite ι] (hL : 0 < L) (ha : DisjointCuts (translates X a) L)
    (hb : DisjointCuts (translates Y b) L)
    (hX : L ≤ sys X) (hY : L ≤ sys Y)
    (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L)

include hX hY sa sb

theorem tip_patch (k : ι × Bool) :
    ∃ P : Patch (Sewn hL ha hb), P.Across k.1 ∧ P.d = k.2 ∧ P.m = 2 ∧
      Centers hL ha hb k ∈ P.e.source ∧ P.e (Centers hL ha hb k) = 0 := by
  obtain ⟨e,r,hr,hs,het,hsrc,h0,hf,hg,he,h⟩ := tip_chart hL ha hb hX hY sa sb k.1 k.2
  let P : Patch (Sewn hL ha hb) := ⟨e,r,tip L k.2,k.2,2,⟨hr,hs⟩,het,Or.inr rfl⟩
  refine ⟨P,⟨tip_mem hL _,fun _ => rfl,hf,hg,fun z hz => (h z hz).1,
    fun z hz => (h z hz).2,?_⟩,rfl,rfl,hsrc,h0⟩
  intro z hz hi
  refine (he z hz hi).trans ?_
  dsimp only [P,tipAngle]
  by_cases hn : 0 ≤ z.re
  · rw [ite_eq_left hn,ite_eq_right (fun h => (not_lt.mpr hn) h.2)]
  · rw [ite_eq_right hn,ite_eq_left (And.intro rfl (lt_of_not_ge hn))]

theorem regular_patch (i : ι) (u : AddCircle L)
    (hne : seam hL ha hb i u ∉ range (Centers hL ha hb)) :
    ∃ P : Patch (Sewn hL ha hb), P.Good ∧ P.m = 1 ∧ seam hL ha hb i u ∈ P.e.source ∧
      P.e (seam hL ha hb i u) = 0 := by
  rcases slit_cases hL u with ⟨d,hd⟩|⟨d,t,ht,rfl⟩
  · exact (hne ⟨(i,d),congrArg (seam hL ha hb i) hd.symm⟩).elim
  obtain ⟨e,r,hr,hs,het,hsrc,h0,hf,hg,he,h⟩ := regular_chart hL ha hb hX hY sa sb i d ht
  let P : Patch (Sewn hL ha hb) := ⟨e,r,t,d,1,⟨hr,hs⟩,het,Or.inl rfl⟩
  have hp : P.Across i := by
    refine ⟨Ioo_subset_Icc_self ht,fun h' => ((by decide : (1:ℕ) ≠ 2) h').elim,hf,hg,
      fun z hz => (h z hz).1,fun z hz => (h z hz).2,?_⟩
    intro z hz hi
    simpa [P] using he z hz hi
  exact ⟨P,Or.inr (Or.inr ⟨i,hp⟩),rfl,hsrc,h0⟩

theorem other_patch (x : Sewn hL ha hb) (hne : x ∉ range (Centers hL ha hb)) :
    ∃ P : Patch (Sewn hL ha hb), P.Good ∧ P.m = 1 ∧ x ∈ P.e.source ∧ P.e x = 0 := by
  let : T2Space (Sewn hL ha hb) := sewn_t2 hL ha hb
  rcases sewn_cases hL ha hb x with ⟨y,rfl⟩|⟨y,rfl⟩
  · by_cases h : y.val.1 ∈ cuts (translates X a) L
    · obtain ⟨⟨i,γ⟩,u,rfl⟩ := on_cut hL ha y h
      rw [left_bank] at hne ⊢
      exact regular_patch hL ha hb hX hY sa sb _ _ hne
    obtain ⟨P,w,hp,hm,hsrc,h0⟩ := outer_patch hL hX sa (fromLeft hL ha hb) y h
      (fun _ hu => left_nhds h hu) (fun _ _ he => (sewing hL ha hb).inclL_injective he)
    exact ⟨P,Or.inl ⟨w,hp⟩,hm,hsrc,h0⟩
  · by_cases h : y.val.1 ∈ cuts (translates Y b) L
    · obtain ⟨⟨i,δ⟩,u,rfl⟩ := on_cut hL hb y h
      have he := right_bank hL ha hb i δ (-u)
      rw [neg_neg] at he
      rw [he] at hne ⊢
      exact regular_patch hL ha hb hX hY sa sb _ _ hne
    obtain ⟨P,w,hp,hm,hsrc,h0⟩ := outer_patch hL hY sb (fromRight hL ha hb) y h
      (fun _ hu => right_nhds h hu) (fun _ _ he => (sewing hL ha hb).inclR_injective he)
    exact ⟨P,Or.inr (Or.inl ⟨w,hp⟩),hm,hsrc,h0⟩

theorem sewn_charts :
    ∃ (J : Type) (C : Charts (Sewn hL ha hb) J) (tips : Finset J),
      (∀ j, j ∈ tips ↔ C.order j = 2) ∧ tips.card = 2 * Nat.card ι ∧
      (↑tips : Set J).PairwiseDisjoint (fun j => (C.chart j).source) ∧ Realized C := by
  choose A hA using tip_patch hL ha hb hX hY sa sb
  exact arrange hX hY sa sb A hA (other_patch hL ha hb hX hY sa sb)

end EveryGenus37.Banks.Patch
