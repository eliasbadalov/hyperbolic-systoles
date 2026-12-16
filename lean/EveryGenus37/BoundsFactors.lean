import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-! Complete an injective list of marked ideals and detector ideals by
the remaining prime divisors of the chosen nonzero integer. -/
noncomputable section
namespace EveryGenus37.Bounds
open NumberField UniqueFactorizationMonoid Finset
open scoped NumberField Classical

theorem complete_factors {E D Q : Type} [Field E] [NumberField E] [Fintype D] [Fintype Q]
    (P : D ⊕ Q → Ideal (𝓞 E)) (inj : Function.Injective P)
    (max : ∀ i, (P i).IsMaximal) (odd : ∀ i, (2 : 𝓞 E) ∉ P i)
    {M : 𝓞 E} (hne : M ≠ 0) (hc : IsCoprime M 2) (det : ∀ d, M ∉ P (.inl d)) :
    ∃ (W : Type) (_ : Fintype W) (A : W ⊕ D ⊕ Q → Ideal (𝓞 E)) (v : W ⊕ D ⊕ Q → ℕ),
      Function.Injective A ∧ (∀ j, A (.inr j) = P j) ∧
      (∀ j, (A j).IsMaximal) ∧ (∀ j, (2 : 𝓞 E) ∉ A j) ∧
      (∀ j, 0 < v j ↔ M ∈ A j) ∧ (∀ w, 0 < v (.inl w)) ∧
      (∀ d, v (.inr (.inl d)) = 0) ∧ Ideal.span {M} = ∏ j, A j ^ v j := by
  let B := Ideal.span ({M} : Set (𝓞 E))
  have hb : B ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hne
  let N := normalizedFactors B
  let T := N.toFinset.filter (fun p => p ∉ Set.range P)
  let W := ↥T
  let A : W ⊕ (D ⊕ Q) → Ideal (𝓞 E) := Sum.elim (fun w => w.val) P
  let v (j) := N.count (A j)
  have mem (w : W) : w.val ∈ N := Multiset.mem_toFinset.mp (mem_filter.mp w.prop).1
  have out (w : W) : w.val ∉ Set.range P := (mem_filter.mp w.prop).2
  have ai : Function.Injective A := by
    rintro (w|i) (u|j) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (out w ⟨j,h.symm⟩).elim
    · exact (out u ⟨i,h⟩).elim
    · exact congrArg Sum.inr (inj h)
  have am (j) : (A j).IsMaximal := by
    rcases j with w|i
    · have pr := prime_of_normalized_factor _ (mem w)
      exact (Ideal.isPrime_of_prime pr).isMaximal pr.ne_zero
    · exact max i
  have pos (j) : 0 < v j ↔ M ∈ A j := by
    have : (A j).IsMaximal := am j
    have ne := Ideal.IsMaximal.ne_bot_of_isIntegral_int (A j)
    have pr : Prime (A j) := Ideal.prime_of_isPrime ne inferInstance
    change 0 < (normalizedFactors B).count (A j) ↔ _
    rw [Multiset.count_pos, mem_normalizedFactors_iff hb, and_iff_right pr,
      Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  have vp (w : W) : 0 < v (.inl w) := Multiset.count_pos.mpr (mem w)
  refine ⟨W, inferInstance, A, v, ai, fun _ => rfl, am, ?_, pos, vp, ?_, ?_⟩
  · rintro (w|i)
    · have : (A (.inl w)).IsMaximal := am _
      exact Ideal.IsPrime.notMem_of_isCoprime_of_mem hc ((pos _).mp (vp w))
    · exact odd i
  · exact fun d => Nat.eq_zero_of_not_pos (fun h => det d ((pos _).mp h))
  let f (p : Ideal (𝓞 E)) := p ^ N.count p
  have sub : N.toFinset ⊆ univ.image A := by
    intro p hp
    by_cases h : p ∈ Set.range P
    · obtain ⟨j,rfl⟩ := h
      exact mem_image.mpr ⟨.inr j,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨.inl ⟨p,mem_filter.mpr ⟨hp,h⟩⟩,mem_univ _,rfl⟩
  calc
    _ = ∏ p ∈ N.toFinset, f p := by
      symm
      refine (Finset.prod_multiset_map_count N id).symm.trans ?_
      rw [Multiset.map_id, Ideal.prod_normalizedFactors_eq_self hb]
    _ = ∏ p ∈ univ.image A, f p := by
      refine prod_subset sub ?_
      intro p _ h
      have e : p ∉ N := fun hp => h (Multiset.mem_toFinset.mpr hp)
      unfold f
      rw [Multiset.count_eq_zero.mpr e, pow_zero]
    _ = _ := prod_image ai.injOn

end EveryGenus37.Bounds
