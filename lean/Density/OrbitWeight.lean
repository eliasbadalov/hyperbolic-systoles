import Density.Generators

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]

structure OrbitWeight (K : Type) [Field K] [NumberField K] where
  ρ : 𝓞 K → ℝ
  zero : ρ 0 = 0
  pos : ∀ x, 0 ≤ ρ x
  orbit : ∀ x : 𝓞 K, x ≠ 0 → HasSum (fun u : (𝓞 K)ˣ => ρ (x*u.val)) 1

namespace OrbitWeight
variable (p : OrbitWeight K)

def value (s : ℝ) (x : 𝓞 K) := p.ρ x * w s (Ideal.span {x}).absNorm

theorem value_pos (s : ℝ) (x : 𝓞 K) : 0 ≤ p.value s x :=
  mul_nonneg (p.pos _) (w_nonneg _ _)

theorem value_zero (s : ℝ) : p.value s 0 = 0 := by rw [value,p.zero,zero_mul]

theorem orbit_sum (J : Id K) (s : ℝ) (I : partners J) :
    HasSum (fun u => p.value s (elem J (I,u)).val.val) (wt s J * wt s I.val) := by
  have h := (p.orbit (gen J I) (gen_ne J I)).mul_right (wt s J * wt s I.val)
  rw [one_mul] at h
  refine h.congr_fun fun u => ?_
  rw [value,span_elem,map_mul,map_mul]
  rfl

theorem ideal_sum {s : ℝ} (hs : 1 < s) (J : Id K) :
    HasSum (fun x : J.val => p.value s x.val) (wt s J * partZ (ClassGroup.mk0 J)⁻¹ s) := by
  have h : Function.support (fun x : J.val => p.value s x.val) ⊆ {x : J.val | x.val ≠ 0} :=
    fun x hx he => hx (by change p.value s x.val = 0; rw [he,p.value_zero])
  apply (hasSum_subtype_iff_of_support_subset h).mp
  let e := Equiv.ofBijective (elem J) (elem_bij J)
  apply e.hasSum_iff.mp
  let f := fun a : partners J × (𝓞 K)ˣ => p.value s (elem J a).val.val
  have ht : HasSum (fun I : partners J => wt s J * wt s I.val)
      (wt s J * partZ (ClassGroup.mk0 J)⁻¹ s) :=
    ((summable_wt hs).subtype _).hasSum.mul_left _
  have hf : Summable f := by
    refine (summable_prod_of_nonneg (f := f) (fun _ => p.value_pos _ _)).mpr
      ⟨fun I => (p.orbit_sum J s I).summable,?_⟩
    exact ht.summable.congr fun I => (p.orbit_sum J s I).tsum_eq.symm
  have he := hf.hasSum.prod_fiberwise (p.orbit_sum J s)
  exact (he.unique ht) ▸ hf.hasSum

set_option maxHeartbeats 600000 in
theorem total {s : ℝ} (hs : 1 < s) :
    HasSum (p.value s) (partZ (1 : Cl K) s) := by
  have h := p.ideal_sum hs 1
  rw [map_one,map_one,inv_one,one_mul] at h
  have he : Function.support (p.value s) ⊆ ((1 : Id K).val : Set (𝓞 K)) := by
    intro x _
    change x ∈ (1 : Ideal (𝓞 K))
    rw [Ideal.one_eq_top]
    trivial
  exact (hasSum_subtype_iff_of_support_subset he).mp h

end OrbitWeight
end Density.Norms
