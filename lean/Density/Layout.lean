import Density.LocalPlan

open NumberField Finset
open scoped Classical NumberField
noncomputable section
namespace Density

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]
  {p d D : ℕ} {H K : Subgroup (E ≃ₐ[k] E)}

theorem LocalPlan.coprime (v : LocalPlan p d H K) {m : 𝓞 E} (h : v.Compatible m) :
    IsCoprime m (p:𝓞 E) := by
  have hd : (p:𝓞 E)^2 ∣ ((d:𝓞 E)*m)^4 - 1 := by
    apply (v.orbit.test _ 2).mpr
    intro g
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change component v.orbit.reduction g _ = 0
    rw [map_sub, map_one, map_pow, map_mul, map_natCast, show 4 = 2*2 by decide,
      pow_mul, v.square_at h g]
    split <;> norm_num
  obtain ⟨t,ht⟩ := (dvd_pow_self (p:𝓞 E) (by decide : (2:ℕ) ≠ 0)).trans hd
  refine ⟨(d:𝓞 E)^4*m^3,-t,?_⟩
  linear_combination ht

structure Layout (k E : Type) [Field k] [NumberField k] [Field E] [NumberField E]
    [Algebra k E] (D : ℕ) where
  S : Finset ℕ
  product : D = ∏ p ∈ S, p
  prime : ∀ p : S, p.val.Prime
  odd : ∀ p : S, 2 < p.val
  child : S → Subgroup (E ≃ₐ[k] E)
  parent : S → Subgroup (E ≃ₐ[k] E)
  plan : ∀ p : S, LocalPlan p.val (D/p.val) (child p) (parent p)

namespace Layout
variable (v : Layout k E D)

theorem divides (p : v.S) : (p.val : 𝓞 E) ∣ (D:𝓞 E) := by
  apply Nat.cast_dvd_cast
  conv_rhs => rw [v.product]
  exact dvd_prod_of_mem (fun x => x) p.prop

lemma pair_coprime {p q : v.S} (h : p ≠ q) : IsCoprime (p.val:𝓞 E) (q.val:𝓞 E) :=
  coprime_cast ((Nat.coprime_primes (v.prime p) (v.prime q)).mpr
    (fun e => h (Subtype.ext e)))

theorem combine (j : ℕ) (b : 𝓞 E) (hb : ∀ p : v.S, IsCoprime b (p.val : 𝓞 E))
    (x : v.S → 𝓞 E) :
    ∃ y : 𝓞 E, b ∣ y-1 ∧ ∀ p : v.S, (p.val : 𝓞 E)^j ∣ y - x p := by
  let t : Option v.S → 𝓞 E := fun i => i.elim b (fun p => (p.val:𝓞 E)^j)
  have hc : Pairwise fun i l => IsCoprime (Ideal.span {t i}) (Ideal.span {t l}) := by
    intro i l h
    apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
    cases i <;> cases l
    · exact (h rfl).elim
    · exact (hb _).pow_right
    · exact (hb _).symm.pow_left
    · exact (v.pair_coprime (fun he => h (congrArg some he))).pow
  obtain ⟨y,hy⟩ := crt_elements (fun i => Ideal.span {t i}) hc (fun i => i.elim 1 x)
  exact ⟨y,Ideal.mem_span_singleton.mp (hy none),
    fun p => Ideal.mem_span_singleton.mp (hy (some p))⟩

structure Fits (m : 𝓞 E) : Prop where
  odd : 2 ∣ m-1
  local_fit : ∀ p, (v.plan p).Compatible m

theorem choose_class :
    ∃ m₀ : 𝓞 E, ∀ m : 𝓞 E, 2 * (D:𝓞 E)^2 ∣ m - m₀ → v.Fits m := by
  have hb (p : v.S) : IsCoprime (2:𝓞 E) (p.val:𝓞 E) := by
    simpa using coprime_cast (R := 𝓞 E) ((v.prime p).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (v.odd p))).symm
  obtain ⟨m₀,h₀,hu⟩ := v.combine 2 2 hb (fun p => (v.plan p).residue)
  refine ⟨m₀,fun m h => ⟨?_,fun p => ?_⟩⟩
  · rw [← sub_add_sub_cancel m m₀]
    exact dvd_add ((dvd_mul_right _ _).trans h) h₀
  · have hd := (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (v.divides p) 2) 2).trans h
    unfold LocalPlan.Compatible
    rw [← sub_add_sub_cancel m m₀]
    exact dvd_add hd (hu p)

theorem Fits.coprime {v : Layout k E D} {m : 𝓞 E} (h : v.Fits m) :
    IsCoprime m (D:𝓞 E) := by
  rw [v.product, Nat.cast_prod]
  exact IsCoprime.prod_right fun p hp => (v.plan ⟨p,hp⟩).coprime (h.local_fit _)

end Layout
end Density
