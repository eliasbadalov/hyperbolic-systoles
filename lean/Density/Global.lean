import Density.Local
import Density.Products
import Density.Arch

open Finset NumberField
open scoped Classical NumberField
namespace Density

variable {k E : Type} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]

theorem clear_integral {E : Type} [Field E] [CharZero E] (S : Finset ℕ) (w : 𝓞 E) (z : E)
    (hp : ∀ p ∈ S, p.Prime)
    (hw : (w:E) = (↑(∏ p ∈ S, p) : E)^2 * z)
    (hd : ∀ p ∈ S, (p:𝓞 E)^2 ∣ w) : IsIntegral ℤ z := by
  obtain ⟨u,hu⟩ := square_product_dvd S w hp hd
  have he := congrArg (algebraMap (𝓞 E) E) hu
  rw [map_mul, map_pow, map_natCast] at he
  change (w:E) = _ at he
  rw [hw] at he
  have hn : (∏ p ∈ S, p) ≠ 0 := (prod_pos (fun p h => (hp p h).pos)).ne'
  have hz : z = u := mul_left_cancel₀ (by exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn)) he
  rw [hz]
  exact u.property

theorem exclude_prime {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) {p : ℕ} (hp : p ∈ S) :
    ¬ p ∣ (∏ q ∈ S, q) / p := by
  have pp := hs p hp
  rw [← mul_prod_erase _ (fun q => q) hp, Nat.mul_div_cancel_left _ pp.pos]
  intro h
  obtain ⟨q,hq,hd⟩ := (pp.prime.dvd_finsetProd_iff (fun q => q)).mp h
  obtain ⟨hne,hm⟩ := mem_erase.mp hq
  exact hne ((Nat.prime_dvd_prime_iff_eq pp (hs q hm)).mp hd).symm

/-- All prime-square denominator obligations are deduced from
pointwise deposits. Indices j = r−i run in the opposite order to i. -/
theorem paired_zero {a : ℕ} (s : Primes.Lists a) [NumberField E]
    (H : ℕ → Subgroup (E ≃ₐ[k] E))
    (hc : ∀ j ≤ r, Nat.card (H j) = 2^j)
    (hm : ∀ j < r, H j ≤ H (j+1))
    (w : 𝓞 E) (z : E) (hw : (w:E) = (s.level:E)^2*z)
    (loc : ∀ j < r, ∀ p ∈ s.primes j, ∃ c : ReductionAt k E p,
      Nonempty (Pairing c (H j) (H (j+1)) w (s.level / p)))
    (hz : house z ≤ smallBound) : z = 0 := by
  have hall : ∀ p ∈ s.all, p.Prime ∧ 2 < p ∧ ∃ i < r, p ∈ s.primes i := by
    have aux (n : ℕ) (hn : n ≤ r) : ∀ p ∈ (range n).biUnion s.primes,
        p.Prime ∧ 2 < p ∧ ∃ i < r, p ∈ s.primes i := by
      intro p hp
      obtain ⟨i, hi, hp⟩ := mem_biUnion.mp hp
      have hir := (mem_range.mp hi).trans_le hn
      have h := s.spec i hir p hp
      have hu := (width_bounds hir).1
      have hl := (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : 30 ≤ width i-1)).trans_lt h.2.1
      exact ⟨h.1, by omega, i, hir, hp⟩
    unfold Primes.Lists.all
    exact aux r le_rfl
  have hd := s.level_all
  generalize s.all = M at hall hd
  have hs (j : ℕ) (hj : j < r) : s.primes j ⊆ M := by
    intro p hp
    have pp := (s.spec j hj p hp).1
    have hdv : p ∣ s.level :=
      (dvd_prod_of_mem (fun q => q) hp).trans (dvd_prod_of_mem s.step (mem_range.mpr hj))
    rw [hd] at hdv
    obtain ⟨q,hq,he⟩ := (pp.prime.dvd_finsetProd_iff (fun q => q)).mp hdv
    rwa [(Nat.prime_dvd_prime_iff_eq pp (hall q hq).1).mp he]
  have hpM : ∀ p ∈ M, p.Prime := fun p hp => (hall p hp).1
  have hmono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) : H i ≤ H j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hm j (by omega))
  let S := (range r).filter (fun j => ∃ p ∈ s.primes j, ¬ (p:𝓞 E)^2 ∣ w)
  have sub : S ⊆ range r := filter_subset _ _
  have hbad (i : ℕ) (hi : i < r) (p : ℕ) (hp : p ∈ s.primes i)
      (h : i ∉ S) : (p:𝓞 E)^2 ∣ w := by
    by_contra hn
    exact h (mem_filter.mpr ⟨mem_range.mpr hi, p, hp, hn⟩)
  refine first_negative S sub z s.step H (fun j h => hc j h.le)
    (fun _ h => scale_small (s.step_square h) hz) ?_ ?_ ?_ (hz.trans_lt small_lt)
  · intro he
    rw [hd] at hw
    apply clear_integral M w z hpM hw
    intro p hp
    obtain ⟨i,hi,hp'⟩ := (hall p hp).2.2
    exact hbad i hi p hp' (by simp [he])
  · intro j hj hmax
    have hjr := mem_range.mp (sub hj)
    apply clear_integral (M \ s.primes j) (integralTrace (H j) w) _
      (fun p hp => hpM p (mem_sdiff.mp hp).1)
    · rw [integralTrace_factor _ w z s.level hw, hd, ← prod_sdiff (f := fun x => x) (hs j hjr),
        Nat.cast_mul, mul_pow, mul_assoc]
      rfl
    intro p hp
    obtain ⟨hpm,hnj⟩ := mem_sdiff.mp hp
    obtain ⟨pp,ho,i,hi,hpi⟩ := hall p hpm
    by_cases h : i ∈ S
    · have hij : i < j := (hmax i h).lt_of_ne (by intro e; exact hnj (e ▸ hpi))
      obtain ⟨c,⟨q⟩⟩ := loc i hi p hpi
      exact pass_parent (hmono hij hjr.le) w pp ho (hc (i+1) hi) q.cancel
    · exact integralTrace_dvd _ _ p (hbad i hi p hpi h)
  · intro j hj
    have hjr := mem_range.mp (sub hj)
    obtain ⟨p,hp,hn⟩ := (mem_filter.mp hj).2
    obtain ⟨c,⟨q⟩⟩ := loc j hjr p hp
    have hex : ∃ g, (q.negative g).Nonempty := by
      by_contra! h
      exact hn (q.positive h)
    obtain ⟨g,hg⟩ := hex
    have hp' := hs j hjr hp
    have hunit : ¬ p ∣ s.level / p := by rw [hd]; exact exclude_prime hpM hp'
    have hdet := q.detect (hall p hp').1 (hall p hp').2.1 hunit (hc j hjr.le)
      (square_capacity hjr (s.spec j hjr p hp).2.1) g hg
    intro h
    have ht : groupTrace (H j) z = 0 :=
      (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr (s.step_pos hjr).ne'))
    apply hdet
    apply RingOfIntegers.ext
    rw [integralTrace_factor _ w z s.level hw, ht, mul_zero]
    rfl

end Density
