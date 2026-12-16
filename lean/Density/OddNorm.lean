import Density.Residues

open NumberField
open scoped NumberField
namespace Density.Quat
variable {E : Type} [Field E] [NumberField E] {N b : 𝓞 E}

theorem smooth_residue (hN : N ≠ 0) (h2 : IsCoprime (2:𝓞 E) N) (P : divisors N)
    (h : b ∈ P.val → IsSquare (-1 : 𝓞 E ⧸ P.val)) :
    ∃ u v c : 𝓞 E ⧸ P.val, u^2 + v^2 = Ideal.Quotient.mk P.val b ∧ 2*u*c = 1 := by
  have : P.val.IsMaximal := P.property.1
  let : Field (𝓞 E ⧸ P.val) := Ideal.Quotient.field _
  have hn : P.val ≠ ⊥ := by
    intro he
    exact hN (Ideal.mem_bot.mp (he ▸ P.property.2))
  have : Finite (𝓞 E ⧸ P.val) :=
    (Ideal.absNorm_ne_zero_iff _).mp (mt Ideal.absNorm_eq_zero_iff.mp hn)
  have h2' : (2 : 𝓞 E ⧸ P.val) ≠ 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk P.val),Ne,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.IsPrime.notMem_of_isCoprime_of_mem h2.symm P.property.2
  exact smooth_squares h2' _ (fun e => h (Ideal.Quotient.eq_zero_iff_mem.mp e))

theorem norm_mod_square (hN : N ≠ 0) (h2 : IsCoprime (2:𝓞 E) N)
    (h : ∀ P : divisors N, b ∈ P.val → IsSquare (-1 : 𝓞 E ⧸ P.val)) :
    ∃ u v : 𝓞 E ⧸ (Ideal.span {N})^2, u^2 + v^2 = Ideal.Quotient.mk _ b := by
  classical
  choose x y d hd using fun P => smooth_residue hN h2 P (h P)
  obtain ⟨u,hu⟩ := patch hN x
  obtain ⟨v,hv⟩ := patch hN y
  obtain ⟨c,hc⟩ := patch hN d
  let I := Ideal.span {N}
  have he : u^2 - (b-v^2) ∈ I.radical := by
    apply radical_test hN
    intro P
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_sub,map_pow,map_pow,hu,hv,
      ← (hd P).1,add_sub_cancel_right,sub_self]
  have hf : 2*u*c-1 ∈ I.radical := by
    apply radical_test hN
    intro P
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,map_mul,map_ofNat,map_one,hu,hc,
      (hd P).2,sub_self]
  obtain ⟨k,hk⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  obtain ⟨w,_,hw⟩ := square_correction I.radical he hf (k+k)
  rw [pow_add] at hw
  have hw' : w^2+v^2-b ∈ I^2 := by
    rw [pow_two I, show w^2+v^2-b = w^2-(b-v^2) by ring]
    exact Ideal.mul_mono hk hk hw
  refine ⟨Ideal.Quotient.mk _ w,Ideal.Quotient.mk _ v,?_⟩
  rw [← map_pow,← map_pow,← map_add]
  exact Ideal.Quotient.eq.mpr hw'

end Density.Quat
