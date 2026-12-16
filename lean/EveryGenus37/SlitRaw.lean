import EveryGenus37.SlitEdges
import EveryGenus37.BanksAction

/-!
Finite words need not be based at a bank. This module works with
arbitrary cut-sheet endpoints and all translates, and converts a
single such step between seam points into a bank-to-bank step.
-/

open Density Set
open scoped UpperHalfPlane Classical unitInterval ENNReal
noncomputable section
namespace EveryGenus37.Slit
open Banks

variable {Z : Type*} [TopologicalSpace Z] {L : ℝ}
  {ι : Type} {p : ℕ} {X : Surface p} {a : ι → Frames}
  {b : Bool} {J : ι × AddCircle L → Z}

namespace SheetMap

def Fibers (P : SheetMap X a b J) : Prop :=
  ∀ s t, P.send s = P.send t ↔ ∃ γ : X.Γ, deck X a L γ t = s

def Step (P : SheetMap X a b J) (x y : Z) (f : Path.Homotopic.Quotient x y) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∃ s t : Sheet X a L, ∃ c : Path s t, ∃ hs : P.send s = x, ∃ ht : P.send t = y,
    mapped P.send c hs ht = f ∧ eVariationOn (fun u => (c u).val.1) univ ≤ ENNReal.ofReal d

variable {P : SheetMap X a b J} {x y z : Z} {f : Path.Homotopic.Quotient x y}
  {g : Path.Homotopic.Quotient y z} {d e : ℝ}

theorem start (h : P.Step x y f d) : x ∈ range P.send := by
  obtain ⟨_,s,_,_,hs,_⟩ := h
  exact ⟨s,hs⟩

theorem finish (h : P.Step x y f d) : y ∈ range P.send := by
  obtain ⟨_,_,t,_,_,ht,_⟩ := h
  exact ⟨t,ht⟩

theorem restart (hp : P.Fibers) (h : P.Step x y f d)
    {s : Sheet X a L} (hs : P.send s = x) :
    ∃ t : Sheet X a L, ∃ c : Path s t, ∃ ht : P.send t = y,
      mapped P.send c hs ht = f ∧ eVariationOn (fun u => (c u).val.1) univ ≤ ENNReal.ofReal d := by
  obtain ⟨_,s',t,c,hs',ht,hc,lc⟩ := h
  obtain ⟨γ,hγ⟩ := (hp s s').mp (hs.trans hs'.symm)
  let D := deck X a L γ
  have same (u : Sheet X a L) : P.send (D u) = P.send u := (hp _ _).mpr ⟨γ,rfl⟩
  let k : Path s (D t) := (c.map D.continuous).cast hγ.symm rfl
  refine ⟨D t,k,(same t).trans ht,?_,?_⟩
  · have eq : P.send.comp k.toContinuousMap = P.send.comp c.toContinuousMap :=
      ContinuousMap.ext (fun u => same (c u))
    rw [← hc]
    apply mapped_agree
    rw [eq]
    exact ContinuousMap.HomotopicRel.refl _
  · refine le_trans ?_ lc
    apply iSup_le
    rintro ⟨n,⟨u,hu,hmem⟩⟩
    have compare (v w : I) : edist (k v).val.1 (k w).val.1 ≤ edist (c v).val.1 (c w).val.1 := by
      change edist ((γ : Frames) • (c v).val.1) ((γ : Frames) • (c w).val.1) ≤ _
      rw [edist_dist,dist_smul,edist_dist]
    exact (Finset.sum_le_sum fun _ _ => compare _ _).trans
      (eVariationOn.sum_le (n := n) (f := fun v => (c v).val.1) hu hmem)

theorem step_merge (hp : P.Fibers) (hf : P.Step x y f d) (hg : P.Step y z g e) :
    P.Step x z (f.trans g) (d+e) := by
  obtain ⟨hd,s,t,c,hs,ht,hc,lc⟩ := hf
  obtain ⟨v,k,hv,hk,lk⟩ := restart hp hg ht
  refine ⟨add_nonneg hd hg.1,s,v,c.trans k,hs,hv,?_,?_⟩
  · rw [mapped_trans _ _ _ _ ht,hc,hk]
  · rw [ENNReal.ofReal_add hd hg.1]
    exact (path_cost_trans (Slit.down _ _) c k).trans_le (add_le_add lc lk)

theorem step_solo (hx : L ≤ sys X) (hp : P.Fibers) {f : Path.Homotopic.Quotient x x}
    (hf : P.Step x x f d) (len : d < L) : f = Path.Homotopic.Quotient.refl x := by
  obtain ⟨hd,s,t,c,hs,ht,hc,lc⟩ := hf
  obtain ⟨γ,hγ⟩ := (hp _ _).mp (ht.trans hs.symm)
  have he : γ = 1 := by
    by_contra hne
    have h := displacement c hd lc
    rw [← hγ,deck_fst] at h
    exact (h.trans_lt len).not_ge (Transfer.lower hx _ hne _)
  rw [he,deck_one] at hγ
  subst t
  have hn := short_contracts P.positive P.spaced c.toContinuousMap (c.source.trans c.target.symm)
    (lc.trans_lt ((ENNReal.ofReal_lt_ofReal_iff P.positive).mpr len))
  have ha : c.toContinuousMap 0 = s := c.source
  rw [ha] at hn
  rw [← hc]
  exact mapped_null _ _ _ hn

theorem step_arc (hp : P.Fibers) {x y : ι × AddCircle L} {f : Arrow J x y}
    (hf : P.Step (J x) (J y) f d) : P.Arc x y f d := by
  refine ⟨hf.1,fun γ => ?_⟩
  obtain ⟨t,c,ht,hc,lc⟩ := restart hp hf (P.proj_point x γ)
  obtain ⟨δ,hδ⟩ := (hp _ _).mp (ht.trans (P.proj_point y 1).symm)
  unfold point at hδ
  rw [deck_boundary,mul_one] at hδ
  subst t
  exact ⟨δ,c,hc,lc⟩

end SheetMap
end EveryGenus37.Slit

