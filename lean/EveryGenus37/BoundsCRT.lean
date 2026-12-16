import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Abel

/-! Single and paired slot observations as explicit residue classes. -/
namespace EveryGenus37.Bounds
variable {R A : Type*} [CommRing R] [CommRing A]

theorem observation (J : Ideal R) (f : R →+* A) (hf : Function.Surjective f)
    (hc : IsCoprime J (RingHom.ker f)) (a : A) :
    ∃ b : R, ∀ z : R, z - b ∈ J * RingHom.ker f ↔ z - 1 ∈ J ∧ f z = a := by
  obtain ⟨u,hu,v,hv,e⟩ := Ideal.isCoprime_iff_exists.mp hc
  obtain ⟨y,hy⟩ := hf a
  have h : f u = 1 := by
    have m := congrArg f e
    rwa [map_add, RingHom.mem_ker.mp hv, add_zero, map_one] at m
  let b := u * (y - 1) + 1
  have hb : b - 1 ∈ J := by
    unfold b
    rw [add_sub_cancel_right]
    exact Ideal.mul_mem_right _ _ hu
  have he : f b = a := by simp [b,h,hy]
  refine ⟨b,fun z => ?_⟩
  rw [Ideal.mul_eq_inf_of_isCoprime hc, Ideal.mem_inf, RingHom.mem_ker,
    map_sub, he, sub_eq_zero]
  apply and_congr_left'
  constructor
  · intro t
    simpa only [sub_add_sub_cancel] using J.add_mem t hb
  · intro t
    simpa only [sub_sub_sub_cancel_right] using J.sub_mem t hb

theorem joint (f g : R →+* A) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hc : IsCoprime (RingHom.ker f) (RingHom.ker g)) :
    Function.Surjective (f.prod g) ∧ RingHom.ker (f.prod g) = RingHom.ker f * RingHom.ker g := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨x,hx⟩ := hf a
    obtain ⟨y,hy⟩ := hg b
    obtain ⟨u,hu,v,hv,e⟩ := Ideal.isCoprime_iff_exists.mp hc
    have h := congrArg f e
    have h' := congrArg g e
    rw [map_add, RingHom.mem_ker.mp hu, zero_add, map_one] at h
    rw [map_add, RingHom.mem_ker.mp hv, add_zero, map_one] at h'
    exact ⟨v*x+u*y, Prod.ext
      (show f (v*x+u*y) = a by simp [h, hx, RingHom.mem_ker.mp hu])
      (show g (v*x+u*y) = b by simp [h', hy, RingHom.mem_ker.mp hv])⟩
  · rw [Ideal.mul_eq_inf_of_isCoprime hc]
    ext z
    simp [RingHom.mem_ker, Prod.ext_iff]

end EveryGenus37.Bounds
