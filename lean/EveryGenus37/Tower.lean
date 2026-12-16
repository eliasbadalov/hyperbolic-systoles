import EveryGenus37.ClassNumber
import Density
import Transfer.Substage

open Density Density.Tower NumberField Module
open scoped NumberField
namespace EveryGenus37

set_option maxRecDepth 4096
set_option exponentiation.threshold 2200000

/-- The small seed has enough room in the strict finite-group inequality.
The class group costs 22382 bits, including the dyadic partition loss.
The two reserve primes are counted among the split places. -/
theorem obstruction {G : Type} [Group G] [Finite G] {d r : ℕ}
    (p : GS.Presentation (GS.aug G) d r)
    (hd : 2920 ≤ d + 3) (hr : r ≤ 22382 + (26 + 2097154)) : False := by
  have h := GS.finite_group_bound p (by omega)
  have hl := Nat.pow_le_pow_left (show 2917 ≤ d by omega) 2
  omega

/-- Existence of finite split stages of unbounded degree, obtained by
the arithmetic norm and relation arguments, without an assumed tower. -/
theorem unbounded_at {R d : ℕ} (k : Type) [Field k] [NumberField k] [IsTotallyReal k]
    (hk : finrank ℚ k = 2) (hcap : R ≤ 22366) (hδ : (discr k).natAbs ≤ 2^(R*2))
    (S T : Finset ℕ) (hdis : Disjoint S T)
    (hp : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime)
    (hq : ∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ∣ (discr k).natAbs)
    (hs : 4*(22382 + (26 + S.card)) ≤ d^2) (ht : d+3 ≤ T.card) (m : ℕ) :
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
  have hu : InvariantBound k L (22382 + (26 + S.card)) := by
    intro A hA x hx hi
    have hv := square_count k hk S hp L hD hsp hd hc A x hx hi
    refine hv.trans ((Nat.mul_le_mul_right _ (quadratic_class hk hcap hδ)).trans ?_)
    rw [← pow_add]
  have h₂ := central_from_squareclasses k L (signs_of_norms quadratic_norms k L e hdeg hD) hu
  have hG : IsPGroup 2 (L ≃ₐ[k] L) :=
    IsPGroup.of_card ((IsGalois.card_aut_eq_finrank k L).trans hdeg)
  obtain ⟨c⟩ := GS.first_cover hG
  obtain ⟨p⟩ := GS.presentation hG c
  have hrel := GS.Rel.rank_le c h₂
  have hdle := Nat.le_of_add_le_add_right hl
  have hge : 2 ≤ d := by
    by_contra! he
    have := Nat.pow_le_pow_left (show d ≤ 1 by omega) 2
    omega
  have hbad := GS.finite_group_bound p (hge.trans hdle)
  have := hs.trans (Nat.pow_le_pow_left hdle 2)
  omega

/-- For each j get K and F of the required degrees simultaneously.
The seed field and prescribed prime set do not depend on j. -/
theorem split_at {R d : ℕ} (k : Type) [Field k] [NumberField k] [IsTotallyReal k]
    (hk : finrank ℚ k = 2) (hcap : R ≤ 22366) (hδ : (discr k).natAbs ≤ 2^(R*2))
    (S T : Finset ℕ) (hdis : Disjoint S T)
    (hp : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime)
    (hq : ∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ∣ (discr k).natAbs)
    (hs : 4*(22382 + (26 + S.card)) ≤ d^2) (ht : d+3 ≤ T.card) (j : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra k K)
      (F : IntermediateField k K),
      IsTotallyReal K ∧ IsTotallyReal F ∧ IsGalois k K ∧ IsGalois k F ∧
      finrank ℚ K = 2^(j+241) ∧ finrank ℚ F = 2^(j+1) ∧ finrank F K = 2^240 ∧
      differentIdeal (𝓞 k) (𝓞 K) = ⊤ ∧
      (discr K).natAbs ≤ 2^(R * finrank ℚ K) ∧
      (∀ p ∈ S, MarkedSplit k K p ∧ MarkedSplit k F p) := by
  obtain ⟨e,he,L,lf,ln,la,lt,lg,hdeg,hD,hsp,_⟩ :=
    unbounded_at k hk hcap hδ S T hdis hp hq hs ht (j+240)
  obtain ⟨K,hkr,hkg,hkdeg⟩ := Transfer.exact_substage he hdeg
  obtain ⟨F,hfr,hfg,hfdeg⟩ := Transfer.exact_substage (show j ≤ j+240 by omega) hkdeg
  have hu := different_below K hD
  have hn : finrank ℚ K = 2 * finrank k K := by rw [← finrank_mul_finrank ℚ k K,hk]
  refine ⟨K,inferInstance,inferInstance,inferInstance,F,hkr,hfr,hkg,hfg,
    ?_,?_,?_,hu,?_,?_⟩
  · rw [hn,hkdeg,← pow_succ']
  · rw [← finrank_mul_finrank ℚ k F,hk,hfdeg,pow_succ']
  · apply Nat.eq_of_mul_eq_mul_left (finrank_pos (R := k) (M := F))
    rw [finrank_mul_finrank,hkdeg,hfdeg,pow_add]
  · rw [discr_unramified k K hu,hn,← mul_assoc,pow_mul]
    exact Nat.pow_le_pow_left hδ _
  · intro p h
    have hK := Transfer.split_below K (hsp p h)
    exact ⟨hK,Transfer.split_below F hK⟩

theorem split_stages (k : Type) [Field k] [NumberField k] [IsTotallyReal k]
    (hk : finrank ℚ k = 2) (hδ : (discr k).natAbs ≤ 2^(22366*2))
    (S T : Finset ℕ) (hdis : Disjoint S T)
    (hp : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime)
    (hq : ∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ∣ (discr k).natAbs)
    (hs : S.card ≤ 2097154) (ht : 2920 ≤ T.card) (j : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra k K)
      (F : IntermediateField k K),
      IsTotallyReal K ∧ IsTotallyReal F ∧ IsGalois k K ∧ IsGalois k F ∧
      finrank ℚ K = 2^(j+241) ∧ finrank ℚ F = 2^(j+1) ∧ finrank F K = 2^240 ∧
      differentIdeal (𝓞 k) (𝓞 K) = ⊤ ∧
      (discr K).natAbs ≤ 2^(22366 * finrank ℚ K) ∧
      (∀ p ∈ S, MarkedSplit k K p ∧ MarkedSplit k F p) := by
  apply split_at (d := 2917) k hk (le_refl 22366) hδ S T hdis hp hq _ ht j
  omega

end EveryGenus37
