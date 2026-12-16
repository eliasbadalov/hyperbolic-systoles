import EveryGenus37.BanksGeometry
import EveryGenus37.BanksSlice
import EveryGenus37.SlitComparison

/-! The marked charts, the comparison sectors and the two donor areas
all live on one and the same compact connected sewn quotient. -/

open Set MeasureTheory Density Metric
open scoped UpperHalfPlane Classical
noncomputable section
namespace EveryGenus37.Banks
open Slit Conformal

variable {p q r : ℕ} {X : Surface p} {Y : Surface q}
    {a b : Fin (r+1) → Frames} {L : ℝ}
    (hL : 0 < L) (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L)

theorem patch_layout {P : Patch (JoinedSpace hL sa sb)} (h : P.Good) :
    Slit.Layout (leftMap hL sa sb) (rightMap hL sa sb) P.e P.r P.m := by
  refine ⟨P.order,?_⟩
  rcases h with ⟨w,h⟩|⟨w,h⟩|⟨i,h⟩
  · left
    rw [P.target]
    exact ⟨w,P.t,P.d,Or.inl h.2.1⟩
  · left
    rw [P.target]
    exact ⟨w,P.t,P.d,Or.inr h.2.1⟩
  · right
    intro d
    cases d
    · exact ⟨b i,P.t,P.d,Or.inr h.2.2.2.1⟩
    · exact ⟨a i,P.t,P.d,Or.inl h.2.2.1⟩

theorem marked_charts [MeasurableSpace (JoinedSpace hL sa sb)] [BorelSpace (JoinedSpace hL sa sb)]
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hx : L ≤ sys X) (hy : L ≤ sys Y) :
    ∃ (J : Type) (C : Charts (JoinedSpace hL sa sb) J) (tips : Finset J),
      (∀ j, j ∈ tips ↔ C.order j = 2) ∧ tips.card = 2 * (r+1) ∧
      (↑tips : Set J).PairwiseDisjoint (fun j => (C.chart j).source) ∧
      Patch.Realized C ∧
      (∀ j, Slit.Layout (leftMap hL sa sb) (rightMap hL sa sb)
        (C.chart j) (C.radius j) (C.order j)) ∧
      ∃ μ₀ : Measure (JoinedSpace hL sa sb), IsFiniteMeasure μ₀ ∧ C.RawArea μ₀ ∧
        μ₀.real univ = 4 * Real.pi * ((p:ℝ)-1) + 4 * Real.pi * ((q:ℝ)-1) := by
  obtain ⟨J,C,tips,hmem,hcard,hd,hc⟩ := Patch.sewn_charts hL
    (disjoint_of_spaced hL sa) (disjoint_of_spaced hL sb) hx hy sa sb
  refine ⟨J,C,tips,hmem,by simpa using hcard,hd,hc,?_,
    Patch.raw_exists C hc.1 hp hq hx hy sa sb⟩
  intro j
  obtain ⟨P,hg,he,hm,hr⟩ := hc.1 j
  rw [he,hr,hm]
  exact patch_layout hL sa sb hg

end EveryGenus37.Banks
