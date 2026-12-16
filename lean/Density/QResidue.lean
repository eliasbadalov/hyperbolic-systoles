import Density.QDet

open NumberField Module Finset
open scoped NumberField Classical
noncomputable section
namespace Density.Quat

variable {E : Type} [Field E] {b α : 𝓞 E}

abbrev modNorm (α : 𝓞 E) := Ideal.Quotient.mk (Ideal.span {α})

abbrev Reduced (b α : 𝓞 E) := Q (modNorm α (-1)) (modNorm α b)

def reduceAt (b α : 𝓞 E) : Order b →+* Reduced b α :=
  changeRing (modNorm α) (-1) b

theorem onto_reduced (b α : 𝓞 E) : Function.Surjective (reduceAt b α) := by
  intro x
  obtain ⟨w₀,h₀⟩ := Ideal.Quotient.mk_surjective x.re
  obtain ⟨w₁,h₁⟩ := Ideal.Quotient.mk_surjective x.imI
  obtain ⟨w₂,h₂⟩ := Ideal.Quotient.mk_surjective x.imJ
  obtain ⟨w₃,h₃⟩ := Ideal.Quotient.mk_surjective x.imK
  exact ⟨⟨w₀,w₁,w₂,w₃⟩,QuaternionAlgebra.ext h₀ h₁ h₂ h₃⟩

theorem right_equiv {x y : Order b} (hx : nrd x = α) (hy : nrd y = α) (ha : α ≠ 0)
    (z : Reduced b α) (he : reduceAt b α x = reduceAt b α y * z) :
    ∃ u : Ones (-1) b, x = y*u.val := by
  obtain ⟨t,rfl⟩ := onto_reduced b α z
  obtain ⟨w,hw⟩ := principal_kernel α (x-y*t) (by
    change reduceAt b α _ = _
    rw [map_sub,map_mul,he,sub_self])
  have heq : x = y*(t+star y*w) := by
    rw [mul_add, ← mul_assoc,mul_conj,hy,← hw,add_sub_cancel]
  rw [heq,nrd_mul,hy] at hx
  have hn := mul_left_cancel₀ ha (hx.trans (mul_one α).symm)
  exact ⟨⟨_,mem_ones hn⟩,heq⟩

theorem meet_units {x y : Order b} (hx : nrd x = α) (hy : nrd y = α) (ha : α ≠ 0)
    {u v : (Reduced b α)ˣ} (he : reduceAt b α x*u.val = reduceAt b α y*v.val) :
    ∃ w : Ones (-1) b, x = y*w.val := by
  apply right_equiv hx hy ha (v.val*↑u⁻¹)
  rw [← mul_assoc,← he,mul_assoc,Units.mul_inv,mul_one]

def Separated (t : Finset (Order b)) : Prop :=
  ∀ x ∈ t, ∀ y ∈ t, ∀ u : Ones (-1) b, x = y*u.val → x = y

variable [NumberField E]

theorem irredundant (b : 𝓞 E) (ha : α ≠ 0) :
    ∃ t : Finset (Order b), RepresentsNorm t α ∧ Separated t := by
  have h : ∃ n : ℕ, ∃ t : Finset (Order b), RepresentsNorm t α ∧ t.card = n := by
    obtain ⟨t,ht⟩ := finite_classes b ha
    exact ⟨_,t,ht,rfl⟩
  obtain ⟨t,ht,hn⟩ := Nat.find_spec h
  refine ⟨t,ht,?_⟩
  intro x hx y hy u he
  by_contra hne
  have h' : RepresentsNorm (t.erase x) α := by
    refine ⟨fun z hz => ht.1 _ (mem_of_mem_erase hz),?_⟩
    intro z hz
    obtain ⟨w,hw,v,hv⟩ := ht.2 z hz
    by_cases hwx : w = x
    · exact ⟨y,mem_erase.mpr ⟨Ne.symm hne,hy⟩,u*v,by rw [hv,hwx,he,mul_assoc]; rfl⟩
    · exact ⟨w,mem_erase.mpr ⟨hwx,hw⟩,v,hv⟩
  have hmin := Nat.find_min' h (m := (t.erase x).card) ⟨t.erase x,h',rfl⟩
  exact (not_lt_of_ge hmin) ((card_erase_lt_of_mem hx).trans_eq hn)

end Density.Quat
