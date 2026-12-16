import Density.GSLinear
import Mathlib.Tactic.Linarith

open Module Submodule LinearMap
noncomputable section
namespace Density.GS

/-- A finite algebra version of the Golod–Shafarevich inequality.
The two maps present the augmentation ideal as a left module. Minimality
of the generators means all relations have entries in the ideal. -/
structure Presentation {A : Type} [Ring A] (I : Ideal A) (d r : ℕ) where
  gen : (Fin d → A) →ₗ[A] A
  rel : (Fin r → A) →ₗ[A] (Fin d → A)
  generates : LinearMap.range gen = I
  exact_at : LinearMap.range rel = LinearMap.ker gen
  minimal : LinearMap.ker gen ≤ layer I d

variable (F : Type) [Field F] {A : Type} [Ring A] [Algebra F A] [FiniteDimensional F A]
    {I : Ideal A} [I.IsTwoSided] {d r : ℕ}

def size (I : Ideal A) (n : ℕ) := finrank F A - dim F (I^n)

theorem size_add (I : Ideal A) (n : ℕ) : size F I n + dim F (I^n) = finrank F A :=
  Nat.sub_add_cancel (Submodule.finrank_le ((I^n : Ideal A).restrictScalars F))

theorem recurrence (p : Presentation I d r) (hI : I ≠ ⊤) (n : ℕ) :
    1 + d * size F I (n+1) ≤ size F I (n+2) + r * size F I n := by
  have hL : (layer (I^(n+1)) d).map p.gen = I^(n+2) := by
    rw [layer, Submodule.map_smul'', Submodule.map_top, p.generates, Ideal.smul_eq_mul, ← Submodule.pow_succ]
  have hR : (layer (I^n) r).map p.rel ≤ p.gen.ker ⊓ layer (I^(n+1)) d := by
    rw [layer, Submodule.map_smul'', Submodule.map_top,p.exact_at]
    refine le_inf Submodule.smul_le_right ?_
    rw [Submodule.pow_succ,layer,Submodule.mul_smul]
    exact Submodule.smul_mono le_rfl p.minimal
  have hLT := map_dim F p.gen (layer (I^(n+1)) d)
  have hRT := map_dim F p.rel (layer (I^n) r)
  rw [hL, layer_dim] at hLT
  rw [layer_dim] at hRT
  have h₁ := mono_dim F hR
  have h₂ := mono_dim F (show p.rel.ker ⊓ layer (I^n) r ≤ p.rel.ker from inf_le_left)
  have hL' := rank_dim F p.gen
  have hR' := rank_dim F p.rel
  rw [p.generates,finrank_pi_fintype] at hL'
  rw [p.exact_at,finrank_pi_fintype] at hR'
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hL' hR'
  have hdim : dim F I < finrank F A := Submodule.finrank_lt
    (show I.restrictScalars F ≠ ⊤ from fun he => hI (by
      ext x
      exact SetLike.ext_iff.mp he x))
  have ha := size_add F I (n+2)
  have hb := congrArg (d * ·) (size_add F I (n+1))
  have hc := congrArg (r * ·) (size_add F I n)
  rw [mul_add] at hb hc
  omega

theorem no_bounded_sequence {d r N : ℕ} (b : ℕ → ℕ)
    (hb : ∀ n, b n ≤ N) (h0 : b 0 = 0) (h1 : 0 < b 1)
    (h : ∀ n, 1 + d * b (n+1) ≤ b (n+2) + r * b n)
    (hd : 2 ≤ d) (hr : 4*r ≤ d^2) : False := by
  have hg (n : ℕ) : d * b n + 2 ≤ 2 * b (n+1) := by
    induction n with
    | zero => change d * b 0 + 2 ≤ 2 * b 1; rw [h0,mul_zero]; omega
    | succ n ih =>
      have ht := Nat.mul_le_mul_left d ih
      have hu := Nat.mul_le_mul_right (b n) hr
      have hh : 2 * r * b n ≤ d * b (n+1) := by nlinarith
      change d * b (n+1) + 2 ≤ 2 * b (n+2)
      nlinarith [h n]
  have hl (n : ℕ) : n ≤ b n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have h' := Nat.mul_le_mul_right (b n) hd
      have := hg n
      omega
  exact Nat.not_succ_le_self N ((hl _).trans (hb _))

include F in
theorem relation_bound (p : Presentation I d r) (hI : I ≠ ⊤) (hd : 2 ≤ d) : d^2 < 4*r := by
  by_contra! hr
  have hs : dim F I < finrank F A := Submodule.finrank_lt
    (show I.restrictScalars F ≠ ⊤ from fun he => hI (by ext x; exact SetLike.ext_iff.mp he x))
  apply no_bounded_sequence (N := finrank F A) (size F I) (fun _ => Nat.sub_le _ _) _ _
    (recurrence F p hI) hd hr
  · have ht : I^0 = ⊤ := by rw [Submodule.pow_zero]; exact Ideal.one_eq_top
    rw [size, ht]
    change finrank F A - finrank F (⊤ : Submodule F A) = 0
    rw [(Submodule.topEquiv (R := F) (M := A)).finrank_eq,Nat.sub_self]
  · simpa only [size,Submodule.pow_one] using Nat.sub_pos_of_lt hs

end Density.GS
