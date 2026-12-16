import Density.Supply
import Density.Schedule
import Mathlib.Data.Set.Card

open Finset
open scoped Classical
namespace Density.Primes

/-- The exact list of requests at every step. The field parameter a is
kept separate from the splitting criterion over higher stages. -/
structure Lists (a : ℕ) where
  primes : ℕ → Finset ℕ
  size : ∀ j < r, (primes j).card = request j
  disjoint : ∀ j < r, ∀ k < r, j ≠ k → Disjoint (primes j) (primes k)
  spec : ∀ j < r, ∀ p ∈ primes j, p.Prime ∧
    2^(width j-1) < p ∧ p < 2^(width j) ∧ ¬ IsSquare (a : ZMod p)

def grid (b : ℕ) := range 61 ×ˢ range (F/b)

theorem grid_size {P t b : ℕ} (hb : 31 ≤ b)
    (hs : (49:ℝ)/100 * (band (b-31)).card ≤ (passing (band (b-31)) P t).card) :
    (grid b).card ≤ (passing (band (b-31)) P t).card := by
  have h : b * (grid b).card ≤ 61*F := by
    rw [grid, card_product, card_range, card_range, mul_left_comm]
    exact Nat.mul_le_mul_left 61 (Nat.mul_div_le _ _)
  have hd := band_size (b-31)
  rw [show b-31+30 = b-1 by omega, Nat.cast_sub hb, Nat.cast_ofNat, sub_add_cancel] at hd
  have hx : (2:ℝ)^30 ≤ 2^(b-1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h' : (b:ℝ) * (grid b).card ≤ 61*(F:ℝ) := by exact_mod_cast h
  have hF : 61*(F:ℝ) < 49/100 * (2:ℝ)^30 := by norm_num [F]
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (mul_le_mul_iff_right₀ hb').mp
  linarith only [h', hF, hx, hd, mul_le_mul_of_nonneg_left hs hb'.le]

theorem grid_mem {j k : ℕ} (hj : j < r) (hk : k < request j) :
    (j%61,k) ∈ grid (width j) := by
  have h := (request_bounds hj).2
  have hw := (width_bounds hj).1
  have h' : request j ≤ F / width j := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < width j), Nat.mul_comm]
    rw [Nat.mul_assoc] at h
    omega
  rw [grid, mem_product, mem_range, mem_range]
  exact ⟨Nat.mod_lt j (by decide), hk.trans_le h'⟩

attribute [local irreducible] grid band

theorem allocate (P t : ℕ) (hs : ∀ i < 13471, (49:ℝ)/100 * (band i).card ≤
    (passing (band i) P t).card) : Nonempty (Lists (P*t)) := by
  let S (b : ℕ) := passing (band (b-31)) P t
  have hx (b : ℕ) (hb : 31 ≤ b) (hu : b ≤ 13501) :
      ∃ f : ℕ × ℕ → ℕ, (∀ x ∈ grid b, f x ∈ S b) ∧ Set.InjOn f (grid b) := by
    have he : (grid b : Set (ℕ × ℕ)).encard ≤ (S b : Set ℕ).encard := by
      simp only [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast grid_size hb (hs (b-31) (by omega))
    obtain ⟨f, hf, hi⟩ := (grid b).finite_toSet.exists_injOn_of_encard_le he
    refine ⟨f, ?_, hi⟩
    intro x h
    have ht := hf (Finset.mem_coe.mpr h)
    exact Finset.mem_coe.mp (Set.mem_preimage.mp ht)
  choose! f hf hinj using hx
  let p (j k : ℕ) := f (width j) (j%61, k)
  have hmem (j : ℕ) (hj : j < r) (k : ℕ) (hk : k < request j) :
      (p j k).Prime ∧ 2^(width j-1) < p j k ∧ p j k < 2^width j ∧
        ¬IsSquare ((P*t:ℕ) : ZMod (p j k)) := by
    obtain ⟨hl, hu, -⟩ := width_bounds hj
    have h : p j k ∈ S (width j) := hf _ hl hu (j%61,k) (grid_mem hj hk)
    unfold S passing at h
    obtain ⟨hm, hn⟩ := mem_filter.mp h
    have h' := band_mem hm
    rw [show width j - 31 + 30 = width j - 1 by omega, Nat.sub_add_cancel hl] at h'
    exact ⟨h'.1, h'.2.1, h'.2.2, by rw [Nat.cast_mul]; exact hn⟩
  have inj (i : ℕ) (hi : i < r) (j : ℕ) (hj : j < r) (k l : ℕ)
      (hk : k < request i) (hl : l < request j) (he : p i k = p j l) : i = j ∧ k = l := by
    have hw : width i = width j := by
      obtain ⟨-, h₁, h₂, -⟩ := hmem i hi k hk
      obtain ⟨-, h₃, h₄, -⟩ := hmem j hj l hl
      rw [he] at h₁ h₂
      rcases lt_trichotomy (width i) (width j) with h|h|h
      · exact False.elim ((h₃.trans h₂).not_ge (Nat.pow_le_pow_right (by decide) (by omega)))
      · exact h
      · exact False.elim ((h₁.trans h₄).not_ge (Nat.pow_le_pow_right (by decide) (by omega)))
    obtain ⟨lo, up, -⟩ := width_bounds hj
    have hki := grid_mem hi hk
    unfold p at he
    rw [hw] at hki he
    have h := hinj _ lo up hki (grid_mem hj hl) he
    have hm : i%61 = j%61 := congrArg Prod.fst h
    refine ⟨?_, congrArg Prod.snd h⟩
    unfold width at hw
    omega
  refine ⟨⟨fun j => (range (request j)).image (p j), ?_, ?_, ?_⟩⟩
  · intro j hj
    rw [card_image_of_injOn, card_range]
    intro k hk l hl he
    exact (inj j hj j hj k l (mem_range.mp hk) (mem_range.mp hl) he).2
  · intro i hi j hj hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨l,hl,he⟩ := mem_image.mp hy
    exact hne (inj i hi j hj _ _ (mem_range.mp hk) (mem_range.mp hl) he.symm).1
  · intro j hj x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    exact hmem j hj k (mem_range.mp hk)

end Density.Primes
