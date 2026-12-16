import Density.ClosedRoots

open NumberField Module
open scoped NumberField
namespace Density.Tower

private theorem self_pair (R : Type) [CommRing R] [IsDedekindDomain R] (Q : Ideal R) [Q.IsMaximal] :
    Q.ramificationIdx R = 1 ∧ Q.inertiaDeg R = 1 := by
  let : Q.LiesOver Q := ⟨by ext x; rfl⟩
  let q : Q.primesOver R := Ideal.primesOver.mk Q Q
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun p : Q.primesOver R => p.val.ramificationIdx R * p.val.inertiaDeg R)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  rw [Ideal.sum_ramification_inertia_eq_finrank,finrank_self] at h
  change Q.ramificationIdx R * Q.inertiaDeg R ≤ 1 at h
  have he := le_antisymm h (Nat.mul_pos (Q.ramificationIdx_pos R) (Q.inertiaDeg_pos R))
  exact ⟨Nat.eq_one_of_mul_eq_one_right he, Nat.eq_one_of_mul_eq_one_left he⟩

theorem start_small (k : Type) [Field k] [NumberField k] [IsTotallyReal k]
    (S : Finset ℕ) :
    Small k S 0 := by
  refine ⟨k,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    by simp,?_,?_,?_⟩
  · have hh := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow k (𝓞 k) k (𝓞 k)
    rw [Module.finrank_self, pow_one] at hh
    exact Ideal.absNorm_eq_one_iff.mp (Nat.eq_of_mul_eq_mul_right
      (Int.natAbs_pos.mpr (discr_ne_zero k)) (hh.symm.trans (one_mul _).symm))
  · intro p _ Q hQ _; exact self_pair (𝓞 k) Q
  · intro Q hQ _; exact self_pair (𝓞 k) Q

/-- Counting problem with the dyadic and archimedean budget written
separately from the norm criterion. -/
def SquareCount : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k],
    finrank ℚ k = 2 → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime) →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra k L] [IsTotallyReal L] [IsGalois k L],
    differentIdeal (𝓞 k) (𝓞 L) = ⊤ → (∀ p ∈ S, MarkedSplit k L p) → Dyadic k L →
    ClosedRoots k L S → ∀ (A : Type) [Finite A] (x : A → Lˣ), (∀ i, Invariant k (x i)) →
    (∀ i j, Same k (x i) (x j) → i = j) →
    Nat.card A ≤ Nat.card (ClassGroup (𝓞 k)) * 2^(26+S.card)

set_option exponentiation.threshold 500000 in
theorem small_tower (hn : QuadraticNorms) (hb : SquareCount)
    (k : Type) [Field k] [NumberField k] [IsTotallyReal k]
    (hk : finrank ℚ k = 2) (hδ : (discr k).natAbs ≤ 2^(C*2))
    (S T : Finset ℕ) (hdis : Disjoint S T)
    (hp : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime)
    (hq : ∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ∣ (discr k).natAbs)
    (hs : S.card = U) (ht : 22000 ≤ T.card) (m : ℕ) :
    ∃ e, m ≤ e ∧ Small k S e := by
  classical
  by_contra! h
  have hle (e : ℕ) (he : Small k S e) : e ≤ m := (lt_of_not_ge (fun h' => h e h' he)).le
  let e := Nat.findGreatest (Small k S) m
  have he : Small k S e := Nat.findGreatest_spec (Nat.zero_le _) (start_small k S)
  have hmax (i : ℕ) (hi : Small k S i) : i ≤ e := Nat.le_findGreatest (hle i hi) hi
  obtain ⟨L,lf,ln,la,lt,lg,hdeg,hD,hsp,hd⟩ := he
  have hc := closed_roots hdeg hD hsp hd hmax
  have h8 := eight_of_closed hk hdis (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩)
    (fun q h => (hq q h).2.2) hsp hc
  have hl := ht.trans (generators_eight k L hk T (fun q h => ⟨(hq q h).1,(hq q h).2.1⟩) h8)
  have hu : InvariantBound k L (U+500026) := by
    intro A hA x hx hi
    have hv := hb k hk S hp L hD hsp hd hc A x hx hi
    refine hv.trans ((Nat.mul_le_mul_right _ (class_bound hk hδ)).trans ?_)
    rw [← pow_add,hs,show 500000 + (26+U) = U+500026 by omega]
  have h₂ := central_from_squareclasses k L (signs_of_norms hn k L e hdeg hD) hu
  have hG : IsPGroup 2 (L ≃ₐ[k] L) :=
    IsPGroup.of_card ((IsGalois.card_aut_eq_finrank k L).trans hdeg)
  obtain ⟨c⟩ := GS.first_cover hG
  obtain ⟨p⟩ := GS.presentation hG c
  exact slack_obstruction p hl (GS.Rel.rank_le c h₂)

end Density.Tower
