import Density.LocalClasses
import Density.ArchBits

open NumberField Module
open scoped NumberField Pointwise
namespace Density.Tower

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    {a b : 𝓞 L} {S : Finset ℕ}

def Avoids (S : Finset ℕ) (a : 𝓞 L) : Prop :=
  ∀ p ∈ insert 2 S, ∀ Q : Ideal (𝓞 L), Q.IsMaximal → (p:𝓞 L) ∈ Q → a ∉ Q

omit [NumberField L] in
theorem Avoids.mul (ha : Avoids S a) (hb : Avoids S b) : Avoids S (a*b) :=
  fun p hp Q hQ hm => Ideal.IsPrime.mul_notMem inferInstance (ha p hp Q hQ hm) (hb p hp Q hQ hm)

theorem odd_bits [IsGalois k L] (hs : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime) :
    ∃ code : 𝓞 L → S → Bool, ∀ x y, Avoids S x → Avoids S y → Stable k (x:L) →
      Stable k (y:L) → code x = code y → GoodOdd k S (x*y) := by
  classical
  have step (p : S) : ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.LiesOver (primeIdealOf k p) := by
    obtain ⟨hp,_,hP⟩ := hs p p.prop
    have hmax : (primeIdealOf k p).IsMaximal := hP.isMaximal
      (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero))
    exact Ideal.exists_maximal_ideal_liesOver_of_isIntegral _
  choose Q hQ hl using step
  let code (x : 𝓞 L) (p : S) := decide (IsSquare (Ideal.Quotient.mk (Q p) x))
  refine ⟨code,?_⟩
  intro x y hx hy hsx hsy he p hp P hP hpP
  let i : S := ⟨p,hp⟩
  obtain ⟨hpr,ho,hpm⟩ := hs p hp
  have hpi : (primeIdealOf k p).IsMaximal := hpm.isMaximal
    (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hpr.ne_zero))
  have hqi : (Q i).IsMaximal := hQ i
  have hli : (Q i).LiesOver (primeIdealOf k p) := hl i
  have hm (R : Ideal (𝓞 L)) [R.LiesOver (primeIdealOf k p)] : (p:𝓞 L) ∈ R := by
    rw [← map_natCast (algebraMap (𝓞 k) (𝓞 L)),← Ideal.mem_of_liesOver R (primeIdealOf k p)]
    exact Ideal.mem_span_singleton_self _
  refine ⟨by simpa using away_nat hpr P (hm P) (Nat.not_dvd_of_pos_of_lt (by decide) ho),?_⟩
  have hp' : p ∈ insert 2 S := Finset.mem_insert_of_mem hp
  have hfi : Finite (𝓞 L ⧸ Q i) := (Ideal.absNorm_ne_zero_iff _).mp
    (mt Ideal.absNorm_eq_zero_iff.mp (Ideal.IsMaximal.ne_bot_of_isIntegral_int _))
  have ht := residue_product (Q i) (hx p hp' _ hqi (hm (Q i))) (hy p hp' _ hqi (hm (Q i)))
    (by simpa [code] using congrFun he i)
  have hne := (hx.mul hy) p hp' _ hP (hm P)
  have hst : Stable k ((↑(x*y : 𝓞 L)):L) := hsx.mul hsy
  obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (primeIdealOf k p) (Q i) P (L ≃ₐ[k] L)
  have hh : (g • Q i).IsMaximal := hg.symm ▸ hP
  rw [← hg] at hne ⊢
  exact square_transport hst (Q i) g hne ht

end Density.Tower
