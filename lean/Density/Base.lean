import Density.Allocation
import Mathlib.Data.Nat.Squarefree

open Finset
namespace Density.Primes

theorem retained {T : Finset ℕ} {t q a e : ℕ} (ht : ∀ p ∈ T, p.Prime)
    (hq : q ∈ T) (hl : ¬ q ∣ t) (he : e^2*a = auxiliaryProduct T*t) : q ∣ a := by
  have hq' := ht q hq
  have hrest : ¬ q ∣ ∏ p ∈ T.erase q, p := by
    intro h
    obtain ⟨p, hp, hd⟩ := (hq'.prime.dvd_finsetProd_iff (fun x => x)).mp h
    obtain ⟨hne, hm⟩ := mem_erase.mp hp
    exact hne ((Nat.prime_dvd_prime_iff_eq hq' (ht p hm)).mp hd).symm
  unfold auxiliaryProduct at he
  rw [← mul_prod_erase T (fun x => x) hq, mul_assoc] at he
  have hdiv : q ∣ e^2*a := by rw [he]; exact dvd_mul_right _ _
  rcases hq'.dvd_mul.mp hdiv with hd|hd
  · have h : q ^ 2 ∣ e^2*a := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hq'.dvd_of_dvd_pow hd) 2) _
    rw [he, pow_two] at h
    exact False.elim ((hq'.not_dvd_mul hrest hl) (Nat.dvd_of_mul_dvd_mul_left hq'.pos h))
  · exact hd

theorem Lists.square_part {a e n : ℕ} (s : Lists n) (he : e^2*a = n) : Nonempty (Lists a) := by
  refine ⟨⟨s.primes, s.size, s.disjoint, ?_⟩⟩
  intro j hj p hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := s.spec j hj p hp
  refine ⟨h₁,h₂,h₃, fun ha => h₄ ?_⟩
  rw [← he, Nat.cast_mul, Nat.cast_pow]
  exact (IsSquare.sq _).mul ha

set_option exponentiation.threshold 500000 in
theorem base_supply :
    ∃ (a : ℕ) (T : Finset ℕ), 0 < a ∧ Squarefree a ∧ a ≤ 2^487082 ∧
      22000 ≤ T.card ∧ (∀ q ∈ T, q.Prime ∧ 2^10 < q ∧ q < 2^20 ∧ q ∣ a) ∧
      Nonempty (Lists a) := by
  obtain ⟨S,t,hc,hs,hpos,hub,hl,hpass⟩ := raw_supply
  have ps : ∀ p ∈ S, p.Prime := fun p hp => (hs p hp).1
  have hP : 0 < auxiliaryProduct S := prod_pos (fun p hp => (ps p hp).pos)
  obtain ⟨a,e,ha,he,heq,hsq⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos hP hpos)
  obtain ⟨lists⟩ := allocate _ _ hpass
  refine ⟨a, S.filter (fun q => ¬ q ∣ t), ha, hsq, ?_, ?_, ?_, lists.square_part heq⟩
  · have hp : auxiliaryProduct S ≤ 2^460000 := by
      have h := prod_le_prod₀ (s := S) (f := fun p => p) (g := fun _ => 2^20) (fun _ _ => Nat.zero_le _)
        (fun p h => (hs p h).2.2.le)
      rw [prod_const, hc, ← pow_mul, show 20*23000 = 460000 by decide] at h
      exact h
    calc
      a ≤ e^2*a := Nat.le_mul_of_pos_left _ (by positivity)
      _ = _ := heq
      _ ≤ 2^460000 * 2^27082 := Nat.mul_le_mul hp hub.le
      _ = _ := (pow_add 2 460000 27082).symm
  · unfold losses at hl
    have h := card_filter_add_card_filter_not (s := S) (fun q => q ∣ t)
    omega
  · intro q hq
    obtain ⟨hm, hn⟩ := mem_filter.mp hq
    exact ⟨(hs q hm).1, (hs q hm).2.1, (hs q hm).2.2, retained ps hm hn heq⟩

def Lists.all {a : ℕ} (s : Lists a) := (range r).biUnion s.primes

theorem Lists.count {a : ℕ} (s : Lists a) : s.all.card = U := by
  unfold all U
  rw [card_biUnion (fun i hi j hj h => s.disjoint i (mem_range.mp hi) j (mem_range.mp hj) h)]
  exact sum_congr rfl (fun j hj => s.size j (mem_range.mp hj))

private theorem marked_aux {a p n : ℕ} (s : Lists a) (hn : n ≤ r)
    (hp : p ∈ (range n).biUnion s.primes) :
    p.Prime ∧ 2^30 < p ∧ ¬IsSquare (a : ZMod p) := by
  obtain ⟨j, hj, h⟩ := mem_biUnion.mp hp
  have hj' := (mem_range.mp hj).trans_le hn
  obtain ⟨h₁, h₂, -, h₄⟩ := s.spec j hj' p h
  have hw := (width_bounds hj').1
  exact ⟨h₁, (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 30 ≤ width j-1)).trans_lt h₂, h₄⟩

theorem Lists.marked {a : ℕ} (s : Lists a) :
    ∀ p ∈ s.all, p.Prime ∧ 2^30 < p ∧ ¬IsSquare (a : ZMod p) := by
  have aux (n : ℕ) (hn : n ≤ r) : ∀ p ∈ (range n).biUnion s.primes,
      p.Prime ∧ 2^30 < p ∧ ¬IsSquare (a : ZMod p) :=
    fun _ hp => marked_aux s hn hp
  unfold Lists.all
  exact aux r le_rfl

end Density.Primes
