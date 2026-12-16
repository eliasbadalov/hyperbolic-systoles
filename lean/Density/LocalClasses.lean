import Density.ClosedRoots
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

open NumberField Module
open scoped NumberField Pointwise
namespace Density.Tower

variable {k L : Type} [Field k] [Field L] [Algebra k L] {a b : 𝓞 L}

theorem Stable.mul {x y : L} (hx : Stable k x) (hy : Stable k y) : Stable k (x*y) := by
  intro g
  obtain ⟨u,hu⟩ := hx g
  obtain ⟨v,hv⟩ := hy g
  refine ⟨u*v,?_⟩
  rw [map_mul,hu,hv]
  ring

theorem Stable.int_root (ha : Stable k (a:L)) (g : L ≃ₐ[k] L) :
    ∃ c : 𝓞 L, c^2 = act g a * a := by
  obtain ⟨u,hu⟩ := ha g
  have he : ((a:L)*u)^2 = ((act g a * a : 𝓞 L) : L) := by
    change _ = g a * (a:L)
    rw [hu]
    ring
  have hint : IsIntegral ℤ ((a:L)*u) := IsIntegral.of_pow (by decide : 0 < 2)
    (he.symm ▸ (act g a * a).prop)
  exact ⟨⟨_,hint⟩,RingOfIntegers.ext he⟩

theorem act_mem (P : Ideal (𝓞 L)) (g : L ≃ₐ[k] L) (x : 𝓞 L) :
    act g x ∈ g • P ↔ x ∈ P := by
  change g • x ∈ g • P ↔ _
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,inv_smul_smul]

theorem eight_shift (P : Ideal (𝓞 L)) [P.IsPrime] (h₂ : (2:𝓞 L) ∈ P)
    (hn : a ∉ P) (hb : EightAt P b) (c : 𝓞 L) (hc : c^2 = b*a) : EightAt P a := by
  obtain ⟨hnb,x,z,hz,he⟩ := hb
  refine ⟨hn,c*z,x,?_,?_⟩
  · intro hx
    have hh : (8:𝓞 L) ∈ P := by
      rw [show (8:𝓞 L) = 2*4 by norm_num]
      exact P.mul_mem_right _ h₂
    have hm : z^2*b - x^2 ∈ P := P.mem_of_dvd he hh
    have hv : z^2*b ∈ P := by
      simpa using P.add_mem hm (show x^2 ∈ P by rw [pow_two]; exact P.mul_mem_right _ hx)
    exact hz (Ideal.IsPrime.mem_of_pow_mem inferInstance _
      ((Ideal.IsPrime.mem_or_mem inferInstance hv).resolve_right hnb))
  rw [mul_pow,hc,show x^2*a-b*a*z^2 = -(a*(z^2*b-x^2)) by ring]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right he _)

theorem eight_transport (ha : Stable k (a:L)) (P : Ideal (𝓞 L)) [P.IsMaximal]
    (g : L ≃ₐ[k] L) (h₂ : (2:𝓞 L) ∈ g • P) (hn : a ∉ g • P)
    (hp : EightAt P a) : EightAt (g • P) a := by
  obtain ⟨c,hc⟩ := ha.int_root g
  obtain ⟨hne,x,z,hz,he⟩ := hp
  apply eight_shift _ h₂ hn _ c hc
  refine ⟨mt (act_mem P g a).mp hne,act g x,act g z,mt (act_mem P g z).mp hz,?_⟩
  have hh := map_dvd (act g) he
  rwa [map_ofNat,map_sub,map_mul,map_pow,map_pow] at hh

theorem square_shift (P : Ideal (𝓞 L)) [P.IsMaximal]
    (hn : a ∉ P) (hb : SquareAt P b) (c : 𝓞 L) (hc : c^2 = b*a) : SquareAt P a := by
  obtain ⟨hnb,x,hx⟩ := hb
  let F := 𝓞 L ⧸ P
  let : Field F := Ideal.Quotient.field P
  let f := Ideal.Quotient.mk P
  have hx' : f b = f x ^ 2 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq.mpr hx
  have hne : f x ^ 2 ≠ 0 := by rw [← hx']; exact mt Ideal.Quotient.eq_zero_iff_mem.mp hnb
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (f c / f x)
  refine ⟨hn,z,Ideal.Quotient.eq.mp ?_⟩
  change f a = f (z^2)
  change f z = _ at hz
  rw [map_pow,hz,div_pow,← map_pow,hc,map_mul,eq_div_iff hne,← hx',mul_comm]

theorem square_transport (ha : Stable k (a:L)) (P : Ideal (𝓞 L))
    (g : L ≃ₐ[k] L) [(g • P).IsMaximal] (hn : a ∉ g • P) (hp : SquareAt P a) : SquareAt (g • P) a := by
  obtain ⟨c,hc⟩ := ha.int_root g
  obtain ⟨hne,x,hx⟩ := hp
  apply square_shift _ hn _ c hc
  refine ⟨mt (act_mem P g a).mp hne,act g x,?_⟩
  rw [← map_pow,← map_sub,act_mem]
  exact hx

theorem residue_product (P : Ideal (𝓞 L)) [P.IsMaximal] [Finite (𝓞 L ⧸ P)]
    (ha : a ∉ P) (hb : b ∉ P)
    (hs : IsSquare (Ideal.Quotient.mk P a) ↔ IsSquare (Ideal.Quotient.mk P b)) :
    SquareAt P (a*b) := by
  classical
  let F := 𝓞 L ⧸ P
  let : Field F := Ideal.Quotient.field P
  let _ := Fintype.ofFinite F
  let f := Ideal.Quotient.mk P
  have hne := Ideal.IsPrime.mul_notMem (I := P) inferInstance ha hb
  have hi : IsSquare (f (a*b)) := by
    rw [map_mul]
    by_cases hx : IsSquare (f a)
    · exact hx.mul (hs.mp hx)
    apply (quadraticChar_one_iff_isSquare (mul_ne_zero
      (mt Ideal.Quotient.eq_zero_iff_mem.mp ha) (mt Ideal.Quotient.eq_zero_iff_mem.mp hb))).mp
    rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr hx,
      quadraticChar_neg_one_iff_not_isSquare.mpr (mt hs.mpr hx),neg_mul_neg,one_mul]
  obtain ⟨z,hz⟩ := hi
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨hne,x,Ideal.Quotient.eq.mp ?_⟩
  rw [pow_two,map_mul (Ideal.Quotient.mk P) x x]
  exact hz

end Density.Tower
