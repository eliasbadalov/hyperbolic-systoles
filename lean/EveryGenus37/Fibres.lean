import EveryGenus37.SlotMap

open NumberField Module Density Finset
open scoped NumberField Classical
namespace EveryGenus37

variable {k F K : Type} [Field k] [Field F] [Field K] [NumberField k] [NumberField F]
    [NumberField K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    {p : ℕ}

omit [NumberField K] in
theorem relative_split (h : MarkedSplit k K p) (P : Ideal (𝓞 F)) [P.IsMaximal]
    [P.LiesOver (primeIdealOf k p)] (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Q.LiesOver P] :
    Q.ramificationIdx (𝓞 F) = 1 ∧ Q.inertiaDeg (𝓞 F) = 1 := by
  obtain ⟨he,hf⟩ := h Q inferInstance (Ideal.LiesOver.trans Q P (primeIdealOf k p))
  rw [Ideal.ramificationIdx_tower (R := 𝓞 k) P Q] at he
  rw [Ideal.inertiaDeg_tower (R := 𝓞 k) P Q] at hf
  exact ⟨Nat.eq_one_of_dvd_one (by rw [← he]; exact dvd_mul_left _ _),Nat.eq_one_of_dvd_one (by rw [← hf]; exact dvd_mul_left _ _)⟩

theorem fibre_count (P : Ideal (𝓞 F)) [P.IsMaximal]
    (h : ∀ Q : P.primesOver (𝓞 K),
      Q.val.ramificationIdx (𝓞 F) = 1 ∧ Q.val.inertiaDeg (𝓞 F) = 1) :
    Fintype.card (P.primesOver (𝓞 K)) = finrank (𝓞 F) (𝓞 K) := by
  rw [← Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)]
  simp only [(fun Q => (h Q).1), (fun Q => (h Q).2), sum_const, card_univ,
    smul_eq_mul, mul_one]

/-- Every relative fibre has exactly 2^240 distinct slots. Reduction at
arbitrary positive depth, the full CRT and the slot norms use the same
enumeration. This includes the squared depths used for signed traces. -/
theorem fibre_maps (h : MarkedSplit k K p) (P : Ideal (𝓞 F)) [P.IsMaximal]
    [P.LiesOver (primeIdealOf k p)] (hn : P.absNorm = p^2) (hd : finrank F K = 2^240) :
    ∃ q : Fin (2^240) → Ideal (𝓞 K), Function.Injective q ∧
      (∀ i, (q i).IsMaximal ∧ (q i).LiesOver P ∧ (q i).absNorm = p^2) ∧
      ∀ m : ℕ, ∃ σ : Fin (2^240) → 𝓞 K →+* (𝓞 F ⧸ P^m), Trace.SplitSlots P m σ ∧
        (∀ i, RingHom.ker (σ i) = q i ^ m) ∧ (∀ i, Function.Surjective (σ i)) ∧
        Pairwise (fun i j => IsCoprime (RingHom.ker (σ i)) (RingHom.ker (σ j))) := by
  have ef (Q : P.primesOver (𝓞 K)) :
      Q.val.ramificationIdx (𝓞 F) = 1 ∧ Q.val.inertiaDeg (𝓞 F) = 1 := by
    have : Q.val.IsMaximal := Ideal.primesOver.isMaximal Q
    have : Q.val.LiesOver P := Q.prop.2
    exact relative_split h P Q.val
  have hc := fibre_count P ef
  have hr : finrank (𝓞 F) (𝓞 K) = 2^240 := (IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K).symm.trans hd
  let e := (Fintype.equivFinOfCardEq (hc.trans hr)).symm
  let q := fun i => (e i).val
  have hq : Function.Injective q := Subtype.val_injective.comp e.injective
  have hmax (i) : (q i).IsMaximal := Ideal.primesOver.isMaximal (e i)
  have hover (i) : (q i).LiesOver P := (e i).prop.2
  refine ⟨q,hq,fun i => ⟨hmax i,hover i,?_⟩,fun m =>
    slot_maps P q m hq (fun i => ef (e i)) ((Fintype.card_fin _).trans hr.symm)⟩
  have h₁ : (q i).inertiaDeg (𝓞 F) = 1 := (ef (e i)).2
  rw [← Ideal.absNorm_pow_inertiaDeg P (q i),h₁,pow_one,hn]

end EveryGenus37
