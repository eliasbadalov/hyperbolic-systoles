import Density.GenusCharacters
import Density.RootField
import Density.MarkedRadical

open NumberField Module QuadraticAlgebra
open scoped NumberField QuadraticAlgebra
namespace Density.Tower

variable {k L M : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra k L] [Algebra L M] [Algebra k M] [IsScalarTower k L M]

theorem marked_step [IsGalois L M] (hk : finrank ℚ k = 2)
    (hdeg : finrank L M = 2) {a : ℕ} (ha : ¬ IsSquare (a:L))
    (δ : 𝓞 M) (hδ : δ^2 = a)
    {p : ℕ} (hp : p.Prime) (ho : 2 < p) (hpa : ¬p ∣ a) (hs : MarkedSplit k L p) :
    MarkedSplit k M p := by
  intro Q hQ hqp
  let P := Q.under (𝓞 L)
  have hP : P.IsMaximal := inferInstance
  have hpl : P.LiesOver (primeIdealOf k p) := Ideal.LiesOver.tower_bot Q P _
  obtain ⟨he,hf⟩ := hs P hP hpl
  have hn : P.absNorm = p^2 := by
    rw [← Ideal.absNorm_pow_inertiaDeg (primeIdealOf k p) P,hf,pow_one,
      primeIdealOf,Ideal.absNorm_span_natCast,RingOfIntegers.rank,hk]
  have hm : (p:𝓞 L) ∈ P := by
    rw [← map_natCast (algebraMap (𝓞 k) (𝓞 L)),← Ideal.mem_of_liesOver P (primeIdealOf k p)]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨he',hf'⟩ := split_radical hdeg ha δ hδ P Q hp ho hm hn hpa
  rw [Ideal.ramificationIdx_tower (R := 𝓞 k) P Q, Ideal.inertiaDeg_tower (R := 𝓞 k) P Q,
    he,hf,he',hf',one_mul]
  exact ⟨rfl,rfl⟩

theorem unchanged_different (h₁ : differentIdeal (𝓞 k) (𝓞 L) = ⊤)
    (h₂ : differentIdeal (𝓞 L) (𝓞 M) = ⊤) : differentIdeal (𝓞 k) (𝓞 M) = ⊤ := by
  let _ : Algebra (FractionRing (𝓞 k)) (FractionRing (𝓞 L)) := FractionRing.liftAlgebra _ _
  let _ : Algebra (FractionRing (𝓞 k)) (FractionRing (𝓞 M)) := FractionRing.liftAlgebra _ _
  let _ : Algebra (FractionRing (𝓞 L)) (FractionRing (𝓞 M)) := FractionRing.liftAlgebra _ _
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 k) (𝓞 L) (𝓞 M),
    h₁,h₂,Ideal.map_top,Ideal.mul_top]

theorem adjoin_step [IsTotallyReal L] [IsGalois k L] (hk : finrank ℚ k = 2)
    {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ 2 < p)
    {e : ℕ} (he : finrank k L = 2^e) (hu : differentIdeal (𝓞 k) (𝓞 L) = ⊤)
    (hsp : ∀ p ∈ S, MarkedSplit k L p)
    (a : ℕ) (ha : a % 4 = 1) (hn : ¬ IsSquare (a:L))
    (hdis : ∀ p, p.Prime → p ∣ a → p ∣ (discr k).natAbs)
    (havoid : ∀ p ∈ S, ¬p ∣ a) : Occurs k S (e+1) := by
  let : Fact (¬ IsSquare (a:L)) := ⟨hn⟩
  let N := QuadraticAlgebra L (a:L) 0
  let : NumberField N := NumberField.of_module_finite L N
  have hg : IsGalois k N := radical_galois k
  have hd : finrank L N = 2 := Algebra.IsQuadraticExtension.finrank_eq_two L N
  have hw : (ω:N)^2 = (a:N) := by
    rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]; simp
  let δ : 𝓞 N := ⟨ω,IsIntegral.of_pow (by decide : 0 < 2)
    (hw.symm ▸ isIntegral_natCast a)⟩
  have hδ : δ^2 = a := RingOfIntegers.ext hw
  refine ⟨N,inferInstance,inferInstance,inferInstance,radical_real,hg,?_,?_,?_⟩
  · rw [← finrank_mul_finrank k L N,he,hd,pow_succ]
  · apply unchanged_different hu
    obtain ⟨I,hi⟩ := support_square k hk a hdis
    let J := I.map (algebraMap (𝓞 k) (𝓞 L))
    have hj : J^2 = primeIdealOf L a := by
      unfold J
      rw [← Ideal.map_pow,hi,primeIdealOf,Ideal.map_span,Set.image_singleton,map_natCast]
      rfl
    let y : 𝓞 N := ⟨(1+(ω:N))/2,integral_half _ hw ha⟩
    apply different_of_root L N hd hn J hj δ y hδ
    apply RingOfIntegers.ext
    change (2:N)*((1+ω)/2) = 1+ω
    ring
  intro p hp
  exact marked_step hk hd hn δ hδ (hs p hp).1 (hs p hp).2 (havoid p hp) (hsp p hp)

theorem genus_roots [IsTotallyReal L] [IsGalois k L] (hk : finrank ℚ k = 2)
    {S T : Finset ℕ} (hd : Disjoint S T) (hs : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (ht : ∀ q ∈ T, q ∣ (discr k).natAbs)
    {e : ℕ} (he : finrank k L = 2^e) (hu : differentIdeal (𝓞 k) (𝓞 L) = ⊤)
    (hsp : ∀ p ∈ S, MarkedSplit k L p) (hmax : ∀ e', Occurs k S e' → e' ≤ e) :
    GenusRoots L T := by
  intro a ha h
  by_contra hn
  apply Nat.not_succ_le_self e
  exact hmax _ (adjoin_step hk hs he hu hsp a ha hn
    (fun p hp hh => ht p (h p hp hh))
    (fun p hp hh => Finset.disjoint_left.mp hd hp (h p (hs p hp).1 hh)))

end Density.Tower
