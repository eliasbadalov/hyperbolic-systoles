import Density.RadicalSplit

open NumberField Module QuadraticAlgebra
open scoped NumberField QuadraticAlgebra Pointwise
namespace Density.Tower

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

def GoodTwo (a : 𝓞 L) : Prop :=
  ∀ P : Ideal (𝓞 L), P.IsMaximal → (2:𝓞 L) ∈ P → EightAt P a

def GoodOdd (k : Type) [Field k] [NumberField k] [Algebra k L] (S : Finset ℕ) (a : 𝓞 L) : Prop :=
  ∀ p ∈ S, ∀ P : Ideal (𝓞 L), P.IsMaximal → P.LiesOver (primeIdealOf k p) →
    (2:𝓞 L) ∉ P ∧ SquareAt P a

theorem radical_different {M : Type} [Field M] [NumberField M] [Algebra L M] [IsGalois L M]
    (hdeg : finrank L M = 2) {a : 𝓞 L} (ha : ¬ IsSquare (a:L))
    (δ : 𝓞 M) (hδ : δ^2 = algebraMap (𝓞 L) (𝓞 M) a)
    (hJ : IsSquare (Ideal.span {a})) (h₂ : GoodTwo a) :
    differentIdeal (𝓞 L) (𝓞 M) = ⊤ := by
  apply different_of_trivial_inertia
  intro Q hQ σ hσ
  let P := Q.under (𝓞 L)
  have hP : P.IsMaximal := inferInstance
  by_cases h : (2:𝓞 M) ∈ Q
  · have hp : (2:𝓞 L) ∈ P := by rw [Ideal.mem_of_liesOver Q P,map_ofNat]; exact h
    have he := (radical_split hdeg ha δ hδ P Q (.inl ⟨hp,h₂ P hP hp⟩)).1
    have hc : Nat.card (Q.inertia (M ≃ₐ[L] M)) = 1 := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn P Q,
        Ideal.ramificationIdxIn_eq_ramificationIdx P Q (M ≃ₐ[L] M),he]
    let : Subsingleton (Q.inertia (M ≃ₐ[L] M)) := (Nat.card_eq_one_iff_unique.mp hc).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨σ,hσ⟩ : Q.inertia (M ≃ₐ[L] M)) 1)
  by_contra hn
  obtain ⟨J,hj⟩ := hJ
  have hd : δ ≠ 0 := by
    intro hd
    rw [hd,zero_pow (by decide)] at hδ
    have hz : (a : L) = 0 := (algebraMap L M).injective
      ((congrArg (algebraMap (𝓞 M) M) hδ.symm).trans
        ((map_zero _).trans (map_zero _).symm))
    exact ha (by rw [hz]; simp)
  refine inertia_odd _ (act σ) (act_fix σ) J δ hd ?_ (flip hdeg ha δ hδ σ hn) Q h
    (Ideal.mem_inertia.mp hσ)
  rw [← Ideal.map_pow,pow_two,← hj,Ideal.map_span,Set.image_singleton,hδ]

theorem radical_step [IsTotallyReal L] [IsGalois k L]
    {S : Finset ℕ} {e : ℕ} (he : finrank k L = 2^e) (hu : differentIdeal (𝓞 k) (𝓞 L) = ⊤)
    (hsp : ∀ p ∈ S, MarkedSplit k L p) (hd : Dyadic k L)
    {a : 𝓞 L} (ha : ¬ IsSquare (a:L)) (hf : Stable k (a:L)) (hp : AllPositive (a:L))
    (hJ : IsSquare (Ideal.span {a})) (h₂ : GoodTwo a) (ho : GoodOdd k S a) :
    Small k S (e+1) := by
  let : Fact (¬ IsSquare (a:L)) := ⟨ha⟩
  let M := QuadraticAlgebra L (a:L) 0
  let : NumberField M := NumberField.of_module_finite L M
  have hg : IsGalois k M := radical_stable hf
  have hm : finrank L M = 2 := Algebra.IsQuadraticExtension.finrank_eq_two L M
  have hw : (ω:M)^2 = algebraMap L M (a:L) := by
    rw [pow_two,omega_mul_omega_eq_algebraMap]; simp; rfl
  have hi : IsIntegral ℤ (ω:M) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [hw]
    exact (algebraMap (𝓞 L) (𝓞 M) a).prop
  let δ : 𝓞 M := ⟨ω,hi⟩
  have hδ : δ^2 = algebraMap (𝓞 L) (𝓞 M) a := RingOfIntegers.ext hw
  refine ⟨M,inferInstance,inferInstance,inferInstance,radical_positive hp,hg,?_,
    unchanged_different hu (radical_different hm ha δ hδ hJ h₂),?_,?_⟩
  · rw [← finrank_mul_finrank k L M,he,hm,pow_succ]
  · intro p hi' Q hQ hqp
    let P := Q.under (𝓞 L)
    have hP : P.IsMaximal := inferInstance
    have hpl : P.LiesOver (primeIdealOf k p) := Ideal.LiesOver.tower_bot Q P _
    obtain ⟨he',hf'⟩ := hsp p hi' P hP hpl
    obtain ⟨he'',hf''⟩ := radical_split hm ha δ hδ P Q (.inr (ho p hi' P hP hpl))
    rw [Ideal.ramificationIdx_tower (R := 𝓞 k) P Q, Ideal.inertiaDeg_tower (R := 𝓞 k) P Q,
      he',hf',he'',hf'',one_mul]
    exact ⟨rfl,rfl⟩
  · intro Q hQ hq
    let P := Q.under (𝓞 L)
    have hP : P.IsMaximal := inferInstance
    have hpl : (2:𝓞 L) ∈ P := by rw [Ideal.mem_of_liesOver Q P,map_ofNat]; exact hq
    obtain ⟨he',hf'⟩ := hd P hP hpl
    obtain ⟨he'',hf''⟩ := radical_split hm ha δ hδ P Q (.inl ⟨hpl,h₂ P hP hpl⟩)
    rw [Ideal.ramificationIdx_tower (R := 𝓞 k) P Q, Ideal.inertiaDeg_tower (R := 𝓞 k) P Q,
      he',hf',he'',hf'',one_mul]
    exact ⟨rfl,rfl⟩

end Density.Tower
