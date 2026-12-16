import Density.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
namespace Density.Primes.Lists
variable {a : ℕ} (s : Lists a)

def step (j : ℕ) := ∏ p ∈ s.primes j, p
def level := ∏ j ∈ range r, s.step j

theorem step_pos {j : ℕ} (hj : j < r) : 0 < s.step j :=
  prod_pos fun p hp => (s.spec j hj p hp).1.pos

theorem level_pos : 0 < s.level :=
  prod_pos fun _ h => s.step_pos (mem_range.mp h)

theorem step_bound {j : ℕ} (hj : j < r) :
    s.step j ≤ 2^(width j * request j) := by
  have h := prod_le_prod₀ (s := s.primes j) (f := fun p => p) (g := fun _ => 2^width j)
    (fun _ _ => Nat.zero_le _) (fun p hp => (s.spec j hj p hp).2.2.1.le)
  rw [prod_const, s.size j hj, ← pow_mul] at h
  exact h

theorem step_square {j : ℕ} (hj : j < r) :
    (s.step j)^2 * 2^j ≤ 2^(2*F) := by
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (s.step_bound hj) 2)).trans ?_
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_comm _ 2, ← mul_assoc]
  exact (request_bounds hj).2

private theorem prod_bound_aux (n : ℕ) (x b : ℕ → ℕ)
    (h : ∀ j < n, x j ≤ 2^(b j)) (t : ℕ) (ht : (∑ j ∈ range n, b j) = t) :
    (∏ j ∈ range n, x j) ≤ 2^t := by
  rw [← ht, ← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun _ hj => h _ (mem_range.mp hj))

theorem level_bound : s.level ≤ 2^d :=
  prod_bound_aux r s.step (fun j => width j * request j)
    (fun _ hj => s.step_bound hj) d rfl
theorem step_excludes {j p : ℕ} (hj : j < r) (hp : p ∈ s.primes j) :
    ¬p ∣ s.step j / p := by
  have pp := (s.spec j hj p hp).1
  have he : s.step j / p = ∏ q ∈ (s.primes j).erase p, q :=
    by
      unfold step
      rw [← mul_prod_erase _ (fun q => q) hp, Nat.mul_div_cancel_left _ pp.pos]
  rw [he]
  intro h
  obtain ⟨q,hq,hd⟩ := (pp.prime.dvd_finsetProd_iff (fun q => q)).mp h
  obtain ⟨hne,hm⟩ := mem_erase.mp hq
  exact hne ((Nat.prime_dvd_prime_iff_eq pp (s.spec j hj q hm).1).mp hd).symm

theorem level_all : s.level = ∏ p ∈ s.all, p := by
  unfold level all step
  rw [prod_biUnion (fun i hi j hj h => s.disjoint i (mem_range.mp hi) j (mem_range.mp hj) h)]

end Density.Primes.Lists
