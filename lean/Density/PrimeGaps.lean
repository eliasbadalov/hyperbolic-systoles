import Density.Products
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

open Finset
namespace Density.Primes.Lists

theorem odd_sum (t : Finset ℕ) (h : ∀ x ∈ t, x%2 = 1) :
    t.card^2 ≤ ∑ x ∈ t, x := by
  induction t using Finset.induction_on_max with
  | empty => norm_num
  | insert a t hlt ih =>
    have ha : a ∉ t := fun e => (hlt a e).false
    have ho := h a (mem_insert_self _ _)
    have ht (x : ℕ) (hx : x ∈ t) := h x (mem_insert_of_mem hx)
    have hi : Set.InjOn (fun x : ℕ => x/2) t := by
      intro x hx y hy he
      change x/2 = y/2 at he
      have := ht x hx
      have := ht y hy
      omega
    have hcard : t.card ≤ a/2 := by
      rw [← card_image_of_injOn hi, ← card_range (a/2)]
      refine card_le_card (image_subset_iff.mpr fun x hx => mem_range.mpr ?_)
      have := ht x hx
      have := hlt x hx
      omega
    rw [card_insert_of_notMem ha, sum_insert ha]
    nlinarith [ih ht, show 2*t.card+1 ≤ a by omega]

variable {a : ℕ} (s : Lists a)

def early := (range 61).biUnion s.primes

theorem early_width {j : ℕ} (hj : j < 61) : width j = 31 := by
  unfold width
  omega

theorem early_size : 16000000 ≤ s.early.card := by
  rw [early, card_biUnion (fun i hi j hj h =>
    s.disjoint i ((mem_range.mp hi).trans (by decide : 61 < r))
      j ((mem_range.mp hj).trans (by decide : 61 < r)) h)]
  have hl : 16000000 ≤ ∑ _j ∈ range 61, (270000 : ℕ) := by
    rw [sum_const,card_range,smul_eq_mul]
    decide
  refine hl.trans (sum_le_sum fun j hj => ?_)
  have h := mem_range.mp hj
  rw [s.size _ (h.trans (by decide : 61 < r)),request,early_width h,F]
  omega

theorem early_spec {p : ℕ} (hp : p ∈ s.early) : 0 < p ∧ p < 2^31 ∧ p%2 = 1 := by
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  have h := mem_range.mp hj
  obtain ⟨hq,hl,hu,_⟩ := s.spec j (h.trans (by decide : 61 < r)) p hp
  rw [early_width h] at hl hu
  exact ⟨hq.pos,hu,hq.eq_two_or_odd.resolve_left (by omega)⟩

theorem total_gap : 100000*(2^31) ≤ ∑ p ∈ s.early, (2^31-p) := by
  let f := fun p : ℕ => 2^31-p
  have hi : Set.InjOn f s.early := by
    intro p hp q hq he
    have := (s.early_spec hp).2.1
    have := (s.early_spec hq).2.1
    unfold f at he
    omega
  have ho : ∀ x ∈ s.early.image f, x%2 = 1 := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨_,hl,hu⟩ := s.early_spec hp
    unfold f
    omega
  have hs := odd_sum _ ho
  rw [card_image_of_injOn hi,sum_image hi] at hs
  exact le_trans (by decide : 100000*(2^31) ≤ (16000000:ℕ)^2)
    ((Nat.pow_le_pow_left s.early_size 2).trans hs)

end Density.Primes.Lists
