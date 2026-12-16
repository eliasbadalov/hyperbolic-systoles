import Density.TwoBits
import Density.OddBits

open NumberField Module
open scoped NumberField Pointwise
namespace Density.Tower

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

theorem two_residue (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] (hm : (2:𝓞 L) ∈ Q)
    (he : Q.ramificationIdx ℤ ≤ 2) {x y : 𝓞 L} (hn : x*y ∉ Q)
    (h : Ideal.Quotient.mk (Q^6) x = Ideal.Quotient.mk (Q^6) y) : EightAt Q (x*y) := by
  have hxy : x*y-y^2 ∈ Q^6 := by
    rw [pow_two,← sub_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.Quotient.eq.mp h)
  obtain ⟨z,hz,hd⟩ := clear_two Q hm he _ hxy
  refine ⟨hn,z*y,z,hz,?_⟩
  rwa [mul_pow,← mul_sub]

theorem dyadic_code (hk : finrank ℚ k = 2) (hd : Dyadic k L)
    (P : Zeta.fiber k 2) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.LiesOver P.val ∧ (2:𝓞 L) ∈ Q ∧
      Q.ramificationIdx ℤ ≤ 2 ∧ Nonempty ((𝓞 L ⧸ Q^6) ↪ Fin (2^12)) := by
  have hP := P.prop.1
  obtain ⟨Q,hQ,hlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P.val
  have hp : (2:𝓞 k) ∈ P.val := by
    have he := (Zeta.norm_prime hP).2.2.1
    rw [P.prop.2] at he
    simpa using he
  have hm : (2:𝓞 L) ∈ Q := by
    rw [Ideal.mem_of_liesOver Q P.val,map_ofNat] at hp
    exact hp
  obtain ⟨he,hc⟩ := two_index hk hd Q hm
  refine ⟨Q,hQ,hlo,hm,he,?_⟩
  have hn : (Q^6).absNorm ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.mp (Ideal.IsMaximal.ne_bot_of_isIntegral_int Q))
  let : Finite (𝓞 L ⧸ Q^6) := (Ideal.absNorm_ne_zero_iff _).mp hn
  let _ := Fintype.ofFinite (𝓞 L ⧸ Q^6)
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
  change (Q^6).absNorm ≤ _
  rw [map_pow]
  exact Nat.pow_le_pow_left hc 6

theorem dyadic_bits [IsGalois k L] {S : Finset ℕ}
    (hk : finrank ℚ k = 2) (hd : Dyadic k L) :
    ∃ code : 𝓞 L → Zeta.fiber k 2 → Fin (2^12), ∀ x y, Avoids S x → Avoids S y →
      Stable k (x:L) → Stable k (y:L) → code x = code y → GoodTwo (x*y) := by
  classical
  choose Q hQ hl hm he hi using dyadic_code hk hd
  let f (i : Zeta.fiber k 2) := (hi i).some
  refine ⟨fun x i => f i (Ideal.Quotient.mk (Q i ^ 6) x),?_⟩
  intro x y hx hy hsx hsy hxy R hR hr
  let P := R.under (𝓞 k)
  have hP : P.IsMaximal := inferInstance
  have h₂ : (2:𝓞 k) ∈ P := by rw [Ideal.mem_of_liesOver R P,map_ofNat]; exact hr
  have hf : P.absNorm.minFac = 2 := by
    obtain ⟨hp,_,hp',_⟩ := Zeta.norm_prime hP
    have hdiv : 2 ∣ P.absNorm.minFac := by
      by_contra h
      exact away_nat Nat.prime_two P (by simpa using h₂) h hp'
    exact (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdiv |>.symm
  let i : Zeta.fiber k 2 := ⟨P,hP,hf⟩
  have hn (D : Ideal (𝓞 L)) (hD : D.IsMaximal) (h₂' : (2:𝓞 L) ∈ D) : x*y ∉ D :=
    (hx.mul hy) 2 (Finset.mem_insert_self _ _) D hD (by simpa using h₂')
  have hqi := hQ i
  have hli : (Q i).LiesOver P := hl i
  have ht := two_residue (Q i) (hm i) (he i) (hn _ hqi (hm i))
    ((f i).injective (congrFun hxy i))
  have hne := hn R hR hr
  have hst : Stable k ((↑(x*y : 𝓞 L)):L) := hsx.mul hsy
  obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup P (Q i) R (L ≃ₐ[k] L)
  rw [← hg] at hr hne ⊢
  exact eight_transport hst (Q i) g hr hne ht

end Density.Tower
