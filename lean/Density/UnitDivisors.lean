import Density.UnitCRT

open NumberField Finset
open scoped NumberField Classical
noncomputable section
namespace Density.Quat

variable {E : Type} [Field E] [NumberField E] {α : 𝓞 E}

def reciprocalSum (A : Ideal (𝓞 E)) : ℝ := ∑ I ∈ Ideals.divisors A, 1 / (I.absNorm:ℝ)

theorem reciprocalSum_nonneg (A : Ideal (𝓞 E)) : 0 ≤ reciprocalSum A :=
  sum_nonneg fun _ _ => by positivity

def squareFreePart (t : Finset (divisors α)) := ∏ P ∈ t, P.val

omit [NumberField E] in
theorem part_le (t : Finset (divisors α)) : Ideal.span {α} ≤ squareFreePart t := by
  have hp : (t : Set (divisors α)).Pairwise (fun P Q => IsCoprime P.val Q.val) := by
    intro P _ Q _ h
    have := P.property.1
    have := Q.property.1
    exact Ideal.isCoprime_of_isMaximal fun e => h (Subtype.ext e)
  rw [squareFreePart,Ideal.prod_eq_iInf_of_pairwise_isCoprime hp]
  exact le_iInf fun P => le_iInf fun _ => (Ideal.span_singleton_le_iff_mem _).mpr P.property.2

theorem part_mem (ha : α ≠ 0) (t : Finset (divisors α)) (P : divisors α) :
    P.val ∣ squareFreePart t ↔ P ∈ t := by
  have hp : P.val ≠ ⊥ := fun he => ha (Ideal.mem_bot.mp (he ▸ P.property.2))
  have := P.property.1
  have h := Ideal.prime_of_isPrime hp (inferInstance : Ideal.IsPrime P.val)
  constructor
  · intro hd
    obtain ⟨Q,hQ,hdq⟩ := (h.dvd_finsetProd_iff Subtype.val).mp hd
    have he : Q = P := Subtype.ext (Q.property.1.eq_of_le P.property.1.ne_top
      (Ideal.dvd_iff_le.mp hdq))
    rwa [← he]
  · exact fun h => dvd_prod_of_mem Subtype.val h

theorem part_inj (ha : α ≠ 0) :
    Function.Injective (squareFreePart (α := α)) := by
  intro t u he
  ext P
  rw [← part_mem ha,he,part_mem ha]

theorem reciprocal_product (ha : α ≠ 0) [Fintype (divisors α)] :
    ∏ P : divisors α, (1 + 1 / (P.val.absNorm:ℝ)) ≤ reciprocalSum (Ideal.span {α}) := by
  rw [prod_one_add]
  let t := (univ : Finset (divisors α)).powerset
  have hs : t.image squareFreePart ⊆ Ideals.divisors (Ideal.span {α}) := by
    intro I hI
    obtain ⟨u,_,rfl⟩ := mem_image.mp hI
    exact (Ideals.mem_divisors (mt Ideal.span_singleton_eq_bot.mp ha)).mpr (part_le u)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun I => 1/(I.absNorm:ℝ)) hs
    (fun _ _ _ => by positivity))
  rw [sum_image (part_inj ha).injOn]
  exact le_of_eq (sum_congr rfl fun u _ => by simp [squareFreePart,map_prod,prod_inv_distrib])

end Density.Quat
