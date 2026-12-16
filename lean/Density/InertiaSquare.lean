import Density.SplitOrbit

namespace Density.Tower

/-- If the principal radicand ideal is a square, an automorphism reversing
the square root cannot act trivially on any residue field. The integral
half-translate handles characteristic two. -/
theorem inertia_square {R S : Type} [CommRing R] [CommRing S] [IsDedekindDomain S] [CharZero S]
    (f : R →+* S) (τ : S →+* S) (hf : ∀ x, τ (f x) = f x)
    (J : Ideal R) (δ y : S) (hd : δ ≠ 0) (hy : 2*y = 1+δ)
    (hj : (J.map f)^2 = Ideal.span {δ^2}) (ht : τ δ = -δ)
    (Q : Ideal S) [Q.IsPrime] (hq : ∀ x, τ x - x ∈ Q) : False := by
  have he : τ y - y = -δ := by
    apply mul_left_cancel₀ (two_ne_zero : (2:S) ≠ 0)
    have hu := congrArg τ hy
    rw [map_mul,map_ofNat,map_add,map_one,ht] at hu
    rw [mul_sub,hu,hy]
    ring
  have hm := hq y
  rw [he,neg_mem_iff] at hm
  have h₂ : (2:S) ∉ Q := by
    intro h
    have hone := Q.sub_mem (Q.mul_mem_right y h) hm
    rw [hy,add_sub_cancel_right] at hone
    exact Ideal.IsPrime.ne_top ‹Q.IsPrime› ((Ideal.eq_top_iff_one Q).mpr hone)
  let D := Ideal.span ({δ} : Set S)
  have hh : J.map f ≤ D * Q := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    have hb' : f b ∈ J.map f := Ideal.mem_map_of_mem f hb
    have hdiv : δ ∣ f b := by
      rw [← IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0),← Ideal.mem_span_singleton,← hj]
      exact Ideal.pow_mem_pow hb' _
    obtain ⟨x,hx⟩ := hdiv
    have ht' : τ x = -x := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr hd)
      rw [neg_mul_neg,← ht,← map_mul,← hx,hf]
    have hmem := hq x
    rw [ht',show -x-x = -(2*x) by ring,neg_mem_iff] at hmem
    change f b ∈ D * Q
    rw [hx]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self δ)
      ((Ideal.IsPrime.mem_or_mem ‹Q.IsPrime› hmem).resolve_left h₂)
  have hsq : D^2 = (J.map f)^2 := by rw [hj]; exact Ideal.span_singleton_pow δ 2
  have hle : D^2 ≤ D^2 * Q^2 := by
    rw [← mul_pow]
    exact hsq.le.trans (Ideal.pow_right_mono hh _)
  obtain ⟨B,hB⟩ := Ideal.dvd_iff_le.mpr hle
  have hn : D ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hd
  have hone : 1 = Q^2 * B := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [mul_one,← mul_assoc]
    exact hB
  have htop : (1 : Ideal S) ≤ Q := by
    rw [hone]
    exact Ideal.mul_le_left.trans (Ideal.pow_le_self (by decide : 2 ≠ 0))
  rw [Ideal.one_eq_top] at htop
  exact Ideal.IsPrime.ne_top ‹Q.IsPrime› (top_unique htop)

end Density.Tower
