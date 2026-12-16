import Density.RootCharacters
import Density.Base
import Density.TerminalRanks
import Density.Relators

open NumberField Module Finset
open scoped NumberField

namespace Density.Tower

/-- The elementary genus-field inclusion needed from the maximal stage. -/
def GenusRoots (L : Type) [Field L] (T : Finset ℕ) : Prop :=
  ∀ a : ℕ, a % 4 = 1 → (∀ p : ℕ, p.Prime → p ∣ a → p ∈ T) → IsSquare (a:L)

def factor (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

theorem factor_prime {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ factor s) : q ∈ s := by
  obtain ⟨p,hm,he⟩ := (hq.prime.dvd_finsetProd_iff (fun x => x)).mp hd
  rwa [(Nat.prime_dvd_prime_iff_eq hq (hp p hm)).mp he]

theorem factor_inclusion {s t : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (ht : ∀ p ∈ t, p.Prime) (h : IsSquare (factor s * factor t)) : s ⊆ t := by
  obtain ⟨z,hz⟩ := h
  intro q hq
  by_contra hn
  have he : z^2 * 1 = Primes.auxiliaryProduct s * factor t := by
    rw [mul_one,pow_two,← hz]; rfl
  have h1 := Primes.retained hs hq (fun hd => hn (factor_prime ht (hs q hq) hd)) he
  exact (hs q hq).not_dvd_one h1

theorem cancel_square {a b c : ℕ} (hc : c ≠ 0) (h : IsSquare ((a*c)*(b*c))) :
    IsSquare (a*b) := by
  obtain ⟨z,hz⟩ := h
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(z:ℚ)/c,?_⟩
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr hc) (Nat.cast_ne_zero.mpr hc))]
  exact_mod_cast (show a*b*(c*c) = z*z by rw [← hz]; ring)

theorem residue_class (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 2 < p) :
    ∃ A : Finset (Finset ℕ), 2^T.card ≤ A.card * 2 ∧ (∀ s ∈ A, s ⊆ T) ∧
      ∀ s ∈ A, ∀ t ∈ A, (factor s * factor t) % 4 = 1 := by
  let a := T.powerset.filter fun s => factor s % 4 = 1
  let b := T.powerset.filter fun s => ¬factor s % 4 = 1
  have hsum : a.card + b.card = 2^T.card :=
    (card_filter_add_card_filter_not (s := T.powerset) (fun s => factor s % 4 = 1)).trans (card_powerset _)
  have h₃ (s : Finset ℕ) (hs : s ∈ b) : factor s % 4 = 3 := by
    obtain ⟨hm,hn⟩ := mem_filter.mp hs
    have hodd : ¬ 2 ∣ factor s := by
      intro hd
      have h₂ := factor_prime (fun p h => (hp p (mem_powerset.mp hm h)).1) Nat.prime_two hd
      exact lt_irrefl _ (hp _ (mem_powerset.mp hm h₂)).2
    omega
  by_cases h : b.card ≤ a.card
  · refine ⟨a,by omega,fun s hs => mem_powerset.mp (mem_filter.mp hs).1,?_⟩
    intro s hs t ht
    rw [Nat.mul_mod,(mem_filter.mp hs).2,(mem_filter.mp ht).2]
  · refine ⟨b,by omega,fun s hs => mem_powerset.mp (mem_filter.mp hs).1,?_⟩
    intro s hs t ht
    rw [Nat.mul_mod,h₃ _ hs,h₃ _ ht]

theorem generators_of_roots (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L]
    [Algebra k L] [IsGalois k L] (hk : finrank ℚ k = 2)
    (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 2 < p)
    (hr : GenusRoots L T) : T.card ≤ GS.generators (L ≃ₐ[k] L) + 2 := by
  obtain ⟨A,hA,hsub,hprod⟩ := residue_class T hp
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < A.card by
    have := Nat.two_pow_pos T.card
    omega)
  have : Nonempty A := ⟨⟨t,ht⟩⟩
  have hpr (s : Finset ℕ) (hs : s ∈ A) (p : ℕ) (h : p ∈ s) := (hp p (hsub s hs h)).1
  have hn (s : Finset ℕ) (hs : s ∈ A) : factor s ≠ 0 :=
    prod_ne_zero_iff.mpr fun p h => (hpr s hs p h).ne_zero
  have hc := roots_count k L hk (fun s : A => factor s.val * factor t)
    (fun s => mul_ne_zero (hn _ s.property) (hn _ ht)) (fun s => by
      apply hr _ (hprod _ s.property _ ht)
      intro p hq hd
      rcases hq.dvd_mul.mp hd with h|h
      · exact hsub _ s.property (factor_prime (hpr _ s.property) hq h)
      · exact hsub _ ht (factor_prime (hpr _ ht) hq h))
    (fun i j hij => by
      have h := cancel_square (hn t ht) hij
      apply Subtype.ext
      exact Subset.antisymm (factor_inclusion (hpr _ i.property) (hpr _ j.property) h)
        (factor_inclusion (hpr _ j.property) (hpr _ i.property) (by rw [mul_comm]; exact h)))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_succ]
  exact hA.trans (Nat.mul_le_mul_right _ hc)

/-- Two arithmetic obligations, with cohomology expressed directly by
functions and coboundaries. -/
def TerminalArithmetic : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k],
    finrank ℚ k = 2 → ∀ S T : Finset ℕ, Disjoint S T →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime) →
    (∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ∣ (discr k).natAbs) →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra k L] [IsTotallyReal L] [IsGalois k L],
    ∀ e : ℕ, finrank k L = 2^e → differentIdeal (𝓞 k) (𝓞 L) = ⊤ →
    (∀ p ∈ S, MarkedSplit k L p) → (∀ e', Occurs k S e' → e' ≤ e) →
    GenusRoots L T ∧ GS.CentralBound (L ≃ₐ[k] L) (GS.generators (L ≃ₐ[k] L) + 2 + S.card)

theorem rank_of_arithmetic (h : TerminalArithmetic) : RankInput := by
  intro k kf kn kt hk S T hd hs ht L lf ln la lt lg e he hu hsp hmax
  obtain ⟨hr,hc⟩ := h k hk S T hd hs ht L e he hu hsp hmax
  exact ⟨generators_of_roots k L hk T (fun p hp => ⟨(ht p hp).1,(ht p hp).2.1⟩) hr,
    fun c => GS.Rel.rank_le c hc⟩

theorem tower_of_arithmetic (h : TerminalArithmetic) : RealTowerInput :=
  tower_of_ranks (rank_of_arithmetic h)

end Density.Tower
