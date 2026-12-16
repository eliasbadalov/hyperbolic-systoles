import Transfer.Cover
import Transfer.Bridge
import Transfer.Sew.RiemannDynamicsBridge

open Density
open scoped UpperHalfPlane MatrixGroups
namespace Transfer

variable {g : ℕ} {Γ : Subgroup SL(2,ℝ)} {T : ℝ}

theorem region (X : Surface g) : CompactRegion X := (toChain X).exists_compact_covering

def Gap (H : Subgroup Γ) (T : ℝ) : Prop :=
  ∀ x : Γ, x ∈ H → x ≠ 1 → ∀ z : ℍ, T ≤ dist z (x • z)

theorem Gap.mono {H K : Subgroup Γ} (h : Gap H T) (hk : K ≤ H) : Gap K T :=
  fun x hx => h x (hk hx)

theorem Gap.map {H : Subgroup Γ} (h : Gap H T) :
    ∀ γ : H.map Γ.subtype, γ ≠ 1 → ∀ z : ℍ, T ≤ dist z (γ • z) := by
  rintro ⟨_,x,hx,rfl⟩ he z
  exact h x hx (fun he' => he (Subtype.ext (congrArg Γ.subtype he'))) z

/-- Complete the degree without requiring strong approximation. -/
theorem exact_index (topology : SurfaceAreaInput) (X : Surface g)
    (ha : Area X) (hg : 2 ≤ g) {T : ℝ} (ht : 0 < T)
    (H : Subgroup X.Γ) (hl : Gap H T) {d : ℕ} (hd : 0 < d) (hi : H.index ∣ d) :
    ∃ K : Subgroup X.Γ, K ≤ H ∧ K.index = d := by
  have hpos := Nat.pos_of_dvd_of_pos hi hd
  have : H.FiniteIndex := ⟨hpos.ne'⟩
  obtain ⟨Y,hY,_,_⟩ := cover topology X ha (region X) hg H ht hl.map
  have hmark := Y.marking
  rw [hY] at hmark
  let e := (H.equivMapOfInjective X.Γ.subtype X.Γ.subtype_injective).trans hmark
  obtain ⟨a,he⟩ := hi
  have hap : 0 < a := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at he; omega)
  obtain ⟨L,hL⟩ := subgroup_degree e (Nat.succ_pos _) hap
  refine ⟨L.map H.subtype,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rw [Subgroup.index_map_subtype,hL,mul_comm,he]

theorem exact_cover (topology : SurfaceAreaInput) (X : Surface g)
    (ha : Area X) (hg : 2 ≤ g) {T : ℝ} (ht : 0 < T)
    (H : Subgroup X.Γ) (hl : Gap H T) {d : ℕ} (hd : 0 < d) (hi : H.index ∣ d) :
    ∃ Y : Surface (d * (g-1) + 1), Area Y ∧ T ≤ sys Y := by
  obtain ⟨K,hK,he⟩ := exact_index topology X ha hg ht H hl hd hi
  have : K.FiniteIndex := ⟨by omega⟩
  rw [← he]
  obtain ⟨Y,_,hy⟩ := cover topology X ha (region X) hg K ht (hl.mono hK).map
  exact ⟨Y,hy⟩

end Transfer
