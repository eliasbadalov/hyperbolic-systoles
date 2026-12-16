import Density.QShort

open NumberField Module Matrix Finset
open scoped NumberField Classical MatrixGroups
noncomputable section
namespace Density.Quat

variable {E : Type} [Field E] {σ : Places E} {b α : 𝓞 E}

theorem principal_kernel (α : 𝓞 E) (x : Order b)
    (h : changeRing (Ideal.Quotient.mk (Ideal.span {α})) (-1) b x = 0) :
    ∃ w : Order b, x = algebraMap (𝓞 E) (Order b) α * w := by
  have he (z : 𝓞 E) (hz : Ideal.Quotient.mk (Ideal.span {α}) z = 0) : α ∣ z :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  obtain ⟨w₀,h₀⟩ := he x.re (congrArg QuaternionAlgebra.re h)
  obtain ⟨w₁,h₁⟩ := he x.imI (congrArg QuaternionAlgebra.imI h)
  obtain ⟨w₂,h₂⟩ := he x.imJ (congrArg QuaternionAlgebra.imJ h)
  obtain ⟨w₃,h₃⟩ := he x.imK (congrArg QuaternionAlgebra.imK h)
  refine ⟨⟨w₀,w₁,w₂,w₃⟩,?_⟩
  rw [← Algebra.smul_def]
  exact QuaternionAlgebra.ext h₀ h₁ h₂ h₃

/-- Two integral elements of the same nonzero norm and in the same
class modulo that norm lie in one right orbit of integral norm-one units. -/
theorem same_orbit {x y : Order b} (hx : nrd x = α) (hy : nrd y = α)
    (ha : α ≠ 0) (he : changeRing (Ideal.Quotient.mk (Ideal.span {α})) (-1) b x =
      changeRing (Ideal.Quotient.mk (Ideal.span {α})) (-1) b y) :
    ∃ u : Ones (-1) b, x = y*u.val := by
  obtain ⟨w,hw⟩ := principal_kernel α (x-y) (by rw [map_sub,he,sub_self])
  have heq : x = y*(1+star y*w) := by
    rw [mul_add, mul_one,← mul_assoc,mul_conj,hy,← hw,add_sub_cancel]
  rw [heq,nrd_mul,hy] at hx
  have hn := mul_left_cancel₀ ha (hx.trans (mul_one α).symm)
  exact ⟨⟨_,mem_ones hn⟩,heq⟩

variable [NumberField E]

def RepresentsNorm (t : Finset (Order b)) (α : 𝓞 E) : Prop :=
  (∀ y ∈ t, nrd y = α) ∧ ∀ x : Order b, nrd x = α →
    ∃ y ∈ t, ∃ u : Ones (-1) b, x = y*u.val

theorem finite_classes (b : 𝓞 E) (ha : α ≠ 0) :
    ∃ t : Finset (Order b), RepresentsNorm t α := by
  let I := Ideal.span {α}
  let : Finite (𝓞 E ⧸ I) := (Ideal.absNorm_ne_zero_iff _).mp
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp ha))
  let f := changeRing (Ideal.Quotient.mk I) (-1) b
  let : Finite (Q (Ideal.Quotient.mk I (-1)) (Ideal.Quotient.mk I b)) :=
    Finite.of_injective _ (QuaternionAlgebra.equivTuple _ _ _).injective
  let T := {r | ∃ x : Order b, nrd x = α ∧ f x = r}
  choose y hy using fun r : T => r.property
  let _ := Fintype.ofFinite T
  refine ⟨univ.image y,?_,?_⟩
  · intro x hx
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    exact (hy r).1
  · intro x hx
    let r : T := ⟨f x,x,hx,rfl⟩
    exact ⟨y r,mem_image_of_mem y (mem_univ r),same_orbit hx (hy r).1 ha (hy r).2.symm⟩

def normList (E : Type) [Field E] (R : ℝ) :=
  {α : 𝓞 E | α ≠ 0 ∧ ∀ τ : Places E, ‖τ α‖ ≤ 4*R^2}

theorem finite_normList (R : ℝ) : (normList E R).Finite := by
  refine Set.Finite.of_finite_image (f := fun a : 𝓞 E => (a:E)) ?_
    (fun _ _ _ _ h => RingOfIntegers.ext h)
  apply (Embeddings.finite_of_norm_le E ℂ (4*R^2)).subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x.property,hx.2⟩

variable [IsTotallyReal E]

omit [NumberField E] in
theorem Signature.norm_ne (s : Signature σ (-1) b) {x : Order b} (hx : x ≠ 0) :
    nrd x ≠ 0 := by
  obtain ⟨τ,hτ⟩ := s.other
  intro h
  apply hx
  have hi : Function.Injective (evalInt τ) :=
    (realPlace τ).injective.comp (FaithfulSMul.algebraMap_injective _ _)
  apply change_injective hi
  rw [map_zero]
  exact definite_zero (s.definite τ hτ).1 (s.definite τ hτ).2 _ (by rw [nrd_change,h,map_zero])

end Density.Quat
