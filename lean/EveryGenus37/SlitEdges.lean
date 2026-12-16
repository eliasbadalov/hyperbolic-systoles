import EveryGenus37.SlitParallel
import EveryGenus37.SlitWord

/-!
Arc words for a specified pair of cut sheets. Maps into an arbitrary
target agree pointwise on matched banks with opposite sign. A letter
carries its length budget and can be lifted from any translate of its
initial point. No universal-cover lifting theorem is assumed here.
-/

open Density Set
open scoped UpperHalfPlane Classical unitInterval ENNReal
noncomputable section
namespace EveryGenus37.Slit

variable {Z U V : Type*} [TopologicalSpace Z] [TopologicalSpace U] [TopologicalSpace V]
  {x y z : Z} {s t u : U}

def mapped (F : C(U,Z)) (p : Path s t) (hx : F s = x) (hy : F t = y) :
    Path.Homotopic.Quotient x y :=
  Path.Homotopic.Quotient.mk ((p.map F.continuous).cast hx.symm hy.symm)

theorem mapped_trans (F : C(U,Z)) (c : Path s t) (d : Path t u)
    (hx : F s = x) (hy : F t = y) (hz : F u = z) :
    mapped F (c.trans d) hx hz = (mapped F c hx hy).trans (mapped F d hy hz) := by
  subst x y z
  simp [mapped]

theorem mapped_null (F : C(U,Z)) (c : Path s s) (hx : F s = x)
    (hc : c.Homotopic (Path.refl s)) :
    mapped F c hx hx = Path.Homotopic.Quotient.refl x := by
  subst x
  exact Path.Homotopic.Quotient.eq.mpr (hc.map F)

theorem mapped_agree {v w : V} (F : C(U,Z)) (G : C(V,Z))
    (c : Path s t) (d : Path v w)
    (hs : F s = x) (ht : F t = y) (hv : G v = x) (hw : G w = y)
    (h : (F.comp c.toContinuousMap).HomotopicRel (G.comp d.toContinuousMap) {0,1}) :
    mapped F c hs ht = mapped G d hv hw :=
  Path.Homotopic.Quotient.eq.mpr h

variable {L : ℝ}

def orient (b : Bool) (q : AddCircle L) : AddCircle L := if b then q else -q

theorem orient_norm (b : Bool) (q : AddCircle L) : ‖orient b q‖ = ‖q‖ := by
  cases b <;> simp [orient]

theorem orient_neg (b : Bool) (q : AddCircle L) : -orient b q = orient (!b) q := by
  cases b <;> simp [orient]

theorem orient_twice (b : Bool) (q : AddCircle L) : orient b (orient b q) = q := by
  cases b <;> simp [orient]

theorem norm_mem (hL : 0 < L) (q : AddCircle L) : ‖q‖ ∈ Icc 0 (L/2) :=
  ⟨norm_nonneg _,by simpa only [abs_of_pos hL] using
    AddCircle.norm_le_half_period L (x := q) hL.ne'⟩

theorem disjoint_of_spaced {ι : Type*} {W : ι → Frames} (hL : 0 < L)
    (sep : Spaced W L) : DisjointCuts W L := by
  intro i j h s hs t ht he
  have h' := sep i j h s hs t ht
  rw [he,dist_self] at h'
  linarith

variable {ι : Type} {p : ℕ} {X : Surface p} {a : ι → Frames}
  {b : Bool} {J : ι × AddCircle L → Z}

/-- Geometric data on a single cut sheet. -/
structure SheetMap (X : Surface p) (a : ι → Frames) (b : Bool)
    (J : ι × AddCircle L → Z) where
  positive : 0 < L
  spaced : Spaced (translates X a) L
  send : C(Many (translates X a) L, Z)
  agree : ∀ (i : ι) (γ : X.Γ) (q : AddCircle L),
    send (boundaryMany positive (disjoint_of_spaced positive spaced) (i,γ) (orient b q)) =
      J (i,q)

namespace SheetMap

variable (P : SheetMap X a b J)

def point (x : ι × AddCircle L) (γ : X.Γ) : Many (translates X a) L :=
  boundaryMany P.positive (disjoint_of_spaced P.positive P.spaced) (x.1,γ) (orient b x.2)

theorem proj_point (x : ι × AddCircle L) (γ : X.Γ) : P.send (P.point x γ) = J x :=
  P.agree _ _ _

theorem coord (x : ι × AddCircle L) (γ : X.Γ) :
    (P.point x γ).val.1 = γ • path (a x.1) ‖x.2‖ := by
  change path ((γ : Frames) * a x.1) ‖orient b x.2‖ = _
  rw [orient_norm,path,mul_smul]
  rfl

def Arc (x y : ι × AddCircle L) (f : Arrow J x y) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∀ γ : X.Γ, ∃ δ : X.Γ, ∃ c : Path (P.point x γ) (P.point y δ),
    mapped P.send c (P.proj_point x γ) (P.proj_point y δ) = f ∧
      eVariationOn (fun t => (c t).val.1) univ ≤ ENNReal.ofReal d

variable {P} {x y z : ι × AddCircle L} {f : Arrow J x y} {g : Arrow J y z} {d e : ℝ}

theorem merge (hf : P.Arc x y f d) (hg : P.Arc y z g e) :
    P.Arc x z (f.trans g) (d+e) := by
  refine ⟨add_nonneg hf.1 hg.1,fun γ => ?_⟩
  obtain ⟨δ,c,hc,lc⟩ := hf.2 γ
  obtain ⟨ε,k,hk,lk⟩ := hg.2 δ
  refine ⟨ε,c.trans k,?_,?_⟩
  · rw [mapped_trans _ _ _ _ (P.proj_point y δ),hc,hk]
  · rw [ENNReal.ofReal_add hf.1 hg.1]
    exact (path_cost_trans (down _ _) c k).trans_le (add_le_add lc lk)

theorem displacement {s t : Many (translates X a) L} (c : Path s t) (hd : 0 ≤ d)
    (lc : eVariationOn (fun u => (c u).val.1) univ ≤ ENNReal.ofReal d) :
    dist s.val.1 t.val.1 ≤ d := by
  have hh := (eVariationOn.edist_le (fun u => (c u).val.1)
    (mem_univ (0:I)) (mem_univ (1:I))).trans lc
  rw [c.source,c.target,edist_dist] at hh
  exact (ENNReal.ofReal_le_ofReal_iff hd).mp hh

theorem translate_cost (hf : P.Arc x y f d) :
    ∃ δ : X.Γ, dist (path (a x.1) ‖x.2‖) (δ • path (a y.1) ‖y.2‖) ≤ d := by
  obtain ⟨δ,c,_,lc⟩ := hf.2 1
  have h := displacement c hf.1 lc
  rw [coord,coord,one_smul] at h
  exact ⟨δ,h⟩

theorem solo (hx : L ≤ sys X) {f : Arrow J x x} (hf : P.Arc x x f d) (hd : d < L) :
    f = Path.Homotopic.Quotient.refl (J x) := by
  obtain ⟨δ,c,hc,lc⟩ := hf.2 1
  have h := displacement c hf.1 lc
  rw [coord,coord,one_smul] at h
  have he : δ = 1 := by
    by_contra hne
    exact (h.trans_lt hd).not_ge (Transfer.lower hx δ hne _)
  subst δ
  have hn := short_contracts P.positive P.spaced c.toContinuousMap (c.source.trans c.target.symm)
    (lc.trans_lt ((ENNReal.ofReal_lt_ofReal_iff P.positive).mpr hd))
  have ha : c.toContinuousMap 0 = P.point x 1 := c.source
  rw [ha] at hn
  rw [← hc]
  exact mapped_null _ _ _ hn

end SheetMap
end EveryGenus37.Slit

