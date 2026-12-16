import EveryGenus37.Fibres
import EveryGenus37.Detector

open NumberField Module Density Finset
open scoped NumberField Classical
namespace EveryGenus37

variable {k K F : Type} [Field k] [Field K] [Field F]
  [NumberField k] [NumberField K] [NumberField F]

theorem product_complete {ι : Type} [Fintype ι] {p : ℕ} (hp : p.Prime)
    (P : ι → Ideal (𝓞 F)) [∀ i, (P i).IsMaximal]
    (sep : Function.Injective P) (hm : ∀ i, (p : 𝓞 F) ∈ P i)
    (hN : ∀ i, (P i).absNorm = p^2) (hc : 2*Fintype.card ι = finrank ℚ F) :
    (∏ i, P i) = primeIdealOf F p := by
  have hle : primeIdealOf F p ≤ ∏ i, P i := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · exact le_iInf₂ fun i _ => (Ideal.span_singleton_le_iff_mem _).mpr (hm i)
    exact fun _ _ _ _ h => Ideal.isCoprime_of_isMaximal (sep.ne h)
  have hprod : Ideal.absNorm (∏ i, P i) = p^finrank ℚ F := by
    rw [map_prod]
    simp only [hN,prod_const,card_univ,← pow_mul,hc]
  have hnorm : (primeIdealOf F p).absNorm = p^finrank ℚ F := by
    rw [primeIdealOf,Ideal.absNorm_span_natCast,RingOfIntegers.rank]
  obtain ⟨J,he⟩ := Ideal.dvd_iff_le.mpr hle
  rw [he,map_mul,hprod] at hnorm
  have hJ : J.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _)
    (hnorm.trans (mul_one _).symm)
  rw [he,Ideal.absNorm_eq_one_iff.mp hJ,← Ideal.one_eq_top,mul_one]

theorem bottom_fibre [Algebra k F] {p : ℕ} (hp : p.Prime)
    (hk : finrank ℚ k = 2) (hi : (primeIdealOf k p).IsPrime)
    (hs : MarkedSplit k F p) {a : ℕ} (ha : 2 * a = finrank ℚ F) :
    ∃ P : Fin a → Ideal (𝓞 F), Function.Injective P ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (primeIdealOf k p) ∧
        (p : 𝓞 F) ∈ P i ∧ (P i).absNorm = p^2) ∧
      (∏ i, P i) = primeIdealOf F p := by
  let A := primeIdealOf k p
  have h₀ : A ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hmax : A.IsMaximal := hi.isMaximal h₀
  have ef (Q : A.primesOver (𝓞 F)) := hs Q.val (Ideal.primesOver.isMaximal Q) Q.prop.2
  have hc : Fintype.card (A.primesOver (𝓞 F)) = a := by
    rw [fibre_count A ef,← IsFractionRing.finrank_eq (𝓞 k) k (𝓞 F) F]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [ha,← finrank_mul_finrank ℚ k F,hk]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let P := fun i => (e i).val
  have sep : Function.Injective P := Subtype.val_injective.comp e.injective
  have hm (i) : (P i).IsMaximal := Ideal.primesOver.isMaximal (e i)
  have ho (i) : (P i).LiesOver A := (e i).prop.2
  have hp' (i) : (p : 𝓞 F) ∈ P i := by
    rw [← map_natCast (algebraMap (𝓞 k) (𝓞 F)),← Ideal.mem_of_liesOver (P i) A]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hn (i) : (P i).absNorm = p^2 := by
    have h₁ : (P i).inertiaDeg (𝓞 k) = 1 := (ef (e i)).2
    rw [← Ideal.absNorm_pow_inertiaDeg A (P i),h₁,pow_one]
    unfold A primeIdealOf
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,hk]
  refine ⟨P,sep,fun i => ⟨hm i,ho i,hp' i,hn i⟩,product_complete hp P sep hp' hn ?_⟩
  rwa [Fintype.card_fin]

omit [NumberField K] [NumberField F] in
theorem unique_below [Algebra F K] {ι I : Type} (P : ι → Ideal (𝓞 F))
    (Q : ι → I → Ideal (𝓞 K)) (hp : Function.Injective P) (hq : ∀ j, Function.Injective (Q j))
    (hover : ∀ j i, (Q j i).LiesOver (P j)) :
    Function.Injective (fun z : ι × I => Q z.1 z.2) := by
  rintro ⟨j,a⟩ ⟨l,b⟩ he
  change Q j a = Q l b at he
  have e₁ := (Ideal.liesOver_iff ..).mp (hover j a)
  have e₂ := (Ideal.liesOver_iff ..).mp (hover l b)
  rw [he] at e₁
  obtain rfl := hp (e₁.trans e₂.symm)
  exact Prod.ext rfl (hq _ he)

theorem distinct_rows {ι I : Type} {p : ι → ℕ} (inj : Function.Injective p)
    (P : ι → I → Ideal (𝓞 F)) (hp : ∀ j, Function.Injective (P j))
    (hn : ∀ j i, (P j i).absNorm = p j ^ 2) :
    Function.Injective (fun z : ι × I => P z.1 z.2) := by
  rintro ⟨j,a⟩ ⟨l,b⟩ he
  change P j a = P l b at he
  have h := congrArg Ideal.absNorm he
  rw [hn,hn] at h
  obtain rfl := inj (Nat.pow_left_injective (by decide : 2 ≠ 0) h)
  exact Prod.ext rfl (hp _ he)

end EveryGenus37
