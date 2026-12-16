import Density.UnitDivisors

open NumberField Finset
open scoped NumberField Classical
noncomputable section
namespace Density.Quat

variable {R : Type} [CommRing R] {a b : R}

theorem unit_nrd {x : Q a b} (h : IsUnit (nrd x)) : IsUnit x := by
  obtain ⟨u,hu⟩ := h
  let v := algebraMap R (Q a b) ↑u⁻¹ * star x
  refine ⟨⟨x,v,?_,?_⟩,rfl⟩
  · unfold v
    rw [← mul_assoc, ← Algebra.commutes, mul_assoc, mul_conj, ← hu, ← map_mul,
      Units.inv_mul,map_one]
  · unfold v
    rw [mul_assoc,conj_mul,← hu,← map_mul,Units.inv_mul,map_one]

theorem unit_count [Finite R] (a b : R) (L : ℝ)
    (h : ∀ c : R, (Nat.card R : ℝ) ≤ (Nat.card (Permitted c):ℝ) * L) (hl : 0 ≤ L) :
    (Nat.card R : ℝ)^4 ≤ (Nat.card (Q a b)ˣ:ℝ) * L := by
  let : Finite (Q a b) := Finite.of_injective _ (Fourier.components a b).injective
  let := Fintype.ofFinite R
  let T := R × R × R
  let c (t : T) := -(a*t.1^2) - b*t.2.1^2 + a*b*t.2.2^2
  let U := Σ t : T, Permitted (c t)
  let q (p : U) : Q a b := ⟨p.2.val,p.1.1,p.1.2.1,p.1.2.2⟩
  have hu (p : U) : IsUnit (q p) := by
    apply unit_nrd
    rw [nrd_eq]
    convert p.2.property using 1
    unfold c q
    ring
  let e (p : U) := (hu p).unit
  have hi : Function.Injective e := by
    rintro ⟨t,x⟩ ⟨u,y⟩ he
    have hq : q ⟨t,x⟩ = q ⟨u,y⟩ := congrArg Units.val he
    have ht : t = u := congrArg (fun p => (p.imI,p.imJ,p.imK)) hq
    subst u
    have hx : x = y := Subtype.ext (congrArg QuaternionAlgebra.re hq)
    rw [hx]
  have he := Nat.card_le_card_of_injective e hi
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) hl)
  have hs := sum_le_sum (s := univ) (fun i _ => h (c i))
  rw [sum_const, card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,← sum_mul,
    ← Nat.cast_sum,← Nat.card_sigma] at hs
  refine le_trans ?_ hs
  unfold T
  rw [Nat.card_prod,Nat.card_prod,Nat.cast_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

variable {E : Type} [Field E] [NumberField E] {α : 𝓞 E}

theorem unit_lower (b : 𝓞 E) (ha : α ≠ 0) :
    ((Ideal.span {α}).absNorm:ℝ)^4 ≤
      (Nat.card (Reduced b α)ˣ:ℝ) * (reciprocalSum (Ideal.span {α}))^4 := by
  let : Finite (𝓞 E ⧸ Ideal.span {α}) := (Ideal.absNorm_ne_zero_iff _).mp
    (Ideals.pos (mt Ideal.span_singleton_eq_bot.mp ha)).ne'
  let := (finite_divisors ha)
  let := Fintype.ofFinite (divisors α)
  apply unit_count (modNorm α (-1)) (modNorm α b) _ _ (by positivity)
  intro c
  refine (residue_fraction ha c).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (prod_nonneg fun _ _ => by positivity) (reciprocal_product ha) _) (by positivity)

end Density.Quat
