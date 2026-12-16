import Transfer.AreaIndex
import Transfer.Cyclic
import Density.Poly.SystolicCore

open Density MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace Transfer

variable {g : ℕ}

def Area (X : Surface g) : Prop :=
  ∃ F : Set ℍ, IsFundamentalDomain X.Γ F volume ∧
    (volume F).toReal = 4 * Real.pi * ((g:ℝ)-1)

def CompactRegion (X : Surface g) : Prop :=
  ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ γ : X.Γ, γ • z ∈ K

theorem lower {X : Surface g} {T : ℝ} (h : T ≤ sys X) (γ : X.Γ) (hγ : γ ≠ 1) (z : ℍ) :
    T ≤ dist z (γ • z) := by
  apply h.trans
  refine csInf_le ?_ (show dist z (γ • z) ∈ displacements X from ⟨γ,hγ,z,rfl⟩)
  exact ⟨0,by rintro _ ⟨_,_,_,rfl⟩; exact dist_nonneg⟩

theorem lower_subgroup {X : Surface g} {T : ℝ} (h : T ≤ sys X) (H : Subgroup X.Γ)
    (γ : H.map X.Γ.subtype) (hγ : γ ≠ 1) (z : ℍ) : T ≤ dist z (γ • z) := by
  have hmem : γ.val ∈ X.Γ := by
    obtain ⟨x,_,hx⟩ := γ.property
    exact hx ▸ x.property
  exact lower h ⟨_,hmem⟩ (fun he => hγ (Subtype.ext (congrArg (fun x : X.Γ => x.val) he))) z

/-- A finite-index subgroup with its own lower bound. The genus is
forced by the area computation, independently of the chosen marking. -/
theorem cover (topology : SurfaceAreaInput) (X : Surface g)
    (ha : Area X) (hk : CompactRegion X) (hg : 2 ≤ g)
    (H : Subgroup X.Γ) [H.FiniteIndex] {T : ℝ} (ht : 0 < T)
    (hl : ∀ γ : H.map X.Γ.subtype, γ ≠ 1 → ∀ z : ℍ, T ≤ dist z (γ • z)) :
    ∃ Y : Surface (H.index * (g-1) + 1),
      Y.Γ = H.map X.Γ.subtype ∧ Area Y ∧ T ≤ sys Y := by
  obtain ⟨K,hK,horb⟩ := hk
  obtain ⟨F,hF,harea⟩ := ha
  let : Countable X.Γ := (SystolicGrowth.UnmarkedQuotient.mk (g := g)
    X.Γ X.discrete X.free X.compact).countable
  have hc := compact_subgroup_image H X.Γ.subtype K hK horb
  obtain ⟨n,E,hn,⟨mark⟩,hE,hvol⟩ := topology _ hc
    ⟨T/2,by positivity,fun γ hγ z => (half_lt_self ht).trans_le (hl γ hγ z)⟩
  have hscale := congrArg ENNReal.toReal (area_index H hF hE)
  rw [hvol,ENNReal.toReal_mul,ENNReal.toReal_natCast,harea] at hscale
  have he : n = H.index * (g-1) + 1 := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
    apply mul_left_cancel₀ (by positivity : 4 * Real.pi ≠ 0)
    linarith
  subst n
  have hsub : (H.map X.Γ.subtype : Set SL(2,ℝ)) ⊆ X.Γ := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hf : ∀ γ : H.map X.Γ.subtype, ∀ z : ℍ, γ • z = z → γ = 1 := by
    intro γ z h
    by_contra hγ
    have hpos := ht.trans_le (hl γ hγ z)
    rw [h,dist_self] at hpos
    exact lt_irrefl _ hpos
  let Y : Surface (H.index * (g-1) + 1) :=
    ⟨_,X.discrete.mono hsub,hf,hc,inferInstance,mark⟩
  refine ⟨Y,rfl,⟨E,hE,hvol⟩,le_csInf (displacements_nonempty Y (by omega)) ?_⟩
  rintro _ ⟨γ,hγ,z,rfl⟩
  exact hl γ hγ z

theorem cyclic_cover (topology : SurfaceAreaInput) (X : Surface g)
    (ha : Area X) (hk : CompactRegion X) (hg : 2 ≤ g)
    {T : ℝ} (ht : 0 < T) (hs : T ≤ sys X) (d : ℕ) (hd : 0 < d) :
    ∃ Y : Surface (d * (g-1) + 1), Area Y ∧ T ≤ sys Y := by
  obtain ⟨H,hH⟩ := subgroup_degree X.marking (by omega) hd
  have : H.FiniteIndex := ⟨by rw [hH]; omega⟩
  obtain ⟨Y,_,hy⟩ := cover topology X ha hk hg H ht (lower_subgroup hs H)
  rw [← hH]
  exact ⟨Y,hy⟩

end Transfer
