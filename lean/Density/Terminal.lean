import Density.Tower
import Density.GroupAlgebra

open NumberField Module
open scoped NumberField
namespace Density.Tower

def Occurs (k : Type) [Field k] [NumberField k] (S : Finset ℕ) (e : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L),
    IsTotallyReal L ∧ IsGalois k L ∧ finrank k L = 2^e ∧
    differentIdeal (𝓞 k) (𝓞 L) = ⊤ ∧ ∀ p ∈ S, MarkedSplit k L p

private theorem self_ef (R : Type) [CommRing R] [IsDedekindDomain R] (Q : Ideal R) [Q.IsMaximal] :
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

theorem initial (k : Type) [Field k] [NumberField k] [IsTotallyReal k]
    (S : Finset ℕ) :
    Occurs k S 0 := by
  refine ⟨k,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    by simp,?_,?_⟩
  · have hh := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow k (𝓞 k) k (𝓞 k)
    rw [Module.finrank_self, pow_one] at hh
    exact Ideal.absNorm_eq_one_iff.mp (Nat.eq_of_mul_eq_mul_right
      (Int.natAbs_pos.mpr (discr_ne_zero k)) (hh.symm.trans (one_mul _).symm))
  intro p _ Q hQ _
  exact self_ef (𝓞 k) Q

/-- The arithmetic input remaining in the finite tower argument.
There is deliberately no numerical largeness condition here. A terminal
stage means that no allowed Galois 2-extension has larger degree. -/
def TerminalPresentationInput : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k],
    finrank ℚ k = 2 → ∀ S T : Finset ℕ, Disjoint S T →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime) →
    (∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ∣ (discr k).natAbs) →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra k L] [IsTotallyReal L] [IsGalois k L],
    ∀ e : ℕ, finrank k L = 2^e → differentIdeal (𝓞 k) (𝓞 L) = ⊤ →
    (∀ p ∈ S, MarkedSplit k L p) → (∀ e', Occurs k S e' → e' ≤ e) →
    ∃ d r : ℕ, T.card ≤ d+2 ∧ r ≤ d+2+S.card ∧
      Nonempty (GS.Presentation (GS.aug (L ≃ₐ[k] L)) d r)

theorem real_tower (arith : TerminalPresentationInput) : RealTowerInput := by
  classical
  intro k kf kn kt hk S T hd hs ht hu m
  have hex : ∃ e, m ≤ e ∧ Occurs k S e := by
    by_contra! h
    have hb (e : ℕ) (he : Occurs k S e) : e ≤ m := (lt_of_not_ge (fun h' => h e h' he)).le
    let e := Nat.findGreatest (Occurs k S) m
    have he : Occurs k S e := Nat.findGreatest_spec (Nat.zero_le _) (initial k S)
    have hmax (i : ℕ) (hi : Occurs k S i) : i ≤ e :=
      Nat.le_findGreatest (hb i hi) hi
    obtain ⟨L,lf,ln,la,lt,lg,hdeg,hD,hsp⟩ := he
    obtain ⟨d,r,hd',hr,⟨p⟩⟩ := arith k hk S T hd hs ht L e hdeg hD hsp hmax
    exact GS.obstruction p hd' hr hu
  obtain ⟨e,hm,L,lf,ln,la,lt,lg,hdeg,hD,hsp⟩ := hex
  exact ⟨L,lf,ln,la,lt,lg,⟨e,hm,hdeg⟩,hD,hsp⟩

end Density.Tower
