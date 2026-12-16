import Density.UnitFraction

open NumberField Finset
open scoped NumberField Classical
noncomputable section
namespace Density.Quat

abbrev Permitted {R : Type} [CommRing R] (c : R) := {x : R // IsUnit (x^2+c)}

theorem crt_fraction {R ι : Type} [CommRing R] [Finite R] [Fintype ι] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, Finite (K i)] (f : R →+* ∀ i, K i) (hf : Function.Surjective f)
    (hu : ∀ x, (∀ i, f x i ≠ 0) → IsUnit x) (c : R) :
    (Nat.card R : ℝ) ≤ (Nat.card (Permitted c) : ℝ) *
      (∏ i, (1 + 1 / (Nat.card (K i) : ℝ)))^4 := by
  let T := ∀ i, Allowed (f c i)
  let g := f.toAddMonoidHom
  choose s hs using fun v => hf v
  let u (t : T) (z : g.ker) := s (fun i => (t i).val) + z.val
  have h (t : T) (z : g.ker) : f (u t z) = fun i => (t i).val := by
    have hz : f z.val = 0 := z.property
    unfold u
    rw [map_add,hs,hz,add_zero]
  let e : ↥g.ker × T → Permitted c := fun ⟨z,t⟩ =>
    ⟨u t z,hu _ fun i => by
      rw [map_add,map_pow,h,Pi.add_apply,Pi.pow_apply]
      exact (t i).property⟩
  have hi : Function.Injective e := by
    rintro ⟨x,t⟩ ⟨y,v⟩ he
    have hh : u t x = u v y := congrArg Subtype.val he
    have heq := congrArg f hh
    rw [h,h] at heq
    have ht : t = v := funext fun i => Subtype.ext (congrFun heq i)
    subst v
    have hx : x = y := Subtype.ext (add_left_cancel hh)
    rw [hx]
  have hc := Nat.card_le_card_of_injective e hi
  rw [Nat.card_prod] at hc
  have hk := prod_le_prod₀ (s := univ) (fun i _ => Nat.cast_nonneg (α := ℝ) (Nat.card (K i)))
    (fun i _ => fraction_field (f c i))
  rw [prod_mul_distrib,prod_pow,← Nat.cast_prod,← Nat.cast_prod,← Nat.card_pi,← Nat.card_pi] at hk
  have hd := AddSubgroup.card_ker_mul_card_of_surjective (f := g) hf
  rw [← hd,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

variable {E : Type} [Field E] [NumberField E] {α : 𝓞 E}

theorem residue_fraction (ha : α ≠ 0) [Fintype (divisors α)]
    (c : 𝓞 E ⧸ Ideal.span {α}) :
    ((Ideal.span {α}).absNorm:ℝ) ≤ (Nat.card (Permitted c):ℝ) *
      (∏ P : divisors α, (1 + 1 / (P.val.absNorm:ℝ)))^4 := by
  let A := Ideal.span {α}
  have hn : A ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp ha
  let : Finite (𝓞 E ⧸ A) := (Ideal.absNorm_ne_zero_iff A).mp (Ideals.pos hn).ne'
  let K (P : divisors α) := 𝓞 E ⧸ P.val
  have hp (P : divisors α) : A ≤ P.val := (Ideal.span_singleton_le_iff_mem _).mpr P.property.2
  let field (P : divisors α) : Field (K P) :=
    let := P.property.1
    Ideal.Quotient.field P.val
  let fin (P : divisors α) : Finite (K P) :=
    (Ideal.absNorm_ne_zero_iff P.val).mp (Ideals.pos (Ideals.ne_bot hn (hp P))).ne'
  let f : (𝓞 E ⧸ A) →+* ∀ P, K P := RingHom.pi fun P => Ideal.Quotient.factor (hp P)
  have hf : Function.Surjective f := by
    intro t
    obtain ⟨y,hy⟩ := patch ha t
    exact ⟨Ideal.Quotient.mk A y,funext hy⟩
  have hu (x : 𝓞 E ⧸ A) (h : ∀ P, f x P ≠ 0) : IsUnit x := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    have hc := maximal_test (N := α) (x := y) fun P hm =>
      h P (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
    have he := hc.map (modNorm α)
    rw [modNorm_zero] at he
    exact isCoprime_zero_right.mp he
  exact crt_fraction f hf hu c

end Density.Quat
