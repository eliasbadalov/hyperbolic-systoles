import Transfer.Weights
import Transfer.Slack

open Real Density
namespace Transfer

/-- Coarse integer budget for slots and residues. -/
theorem slot_cost {m k B P Q M U R : ℕ} (hR : 2 ≤ R) (hb : 0 < B) (hM : 0 < M)
    (hm : m+1 ≤ R) (hk : k ≤ R) (hP : P ≤ R) (hQ : Q ≤ R)
    (hU : U ≤ (m+1)*(Q*M)) :
    m+1 + k*P + B*(2*P*U + M*(k*(2*P))) ≤ R^6 * B * M := by
  have h₁ : m+1 + k*P ≤ R^3 := by
    have hk' := Nat.mul_le_mul hk hP
    nlinarith [Nat.mul_le_mul_right (R*R) hR]
  have h₂ : 2*P*U ≤ 2*R*(R*(R*M)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hP)
      (hU.trans (Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hQ)))
  have h₃ : M*(k*(2*P)) ≤ M*(R*(2*R)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hk (Nat.mul_le_mul_left _ hP))
  have h₄ : 2*P*U + M*(k*(2*P)) ≤ 4*R^3*M := by
    nlinarith [Nat.mul_le_mul_right (R^2*M) hR]
  have h₅ : R^3 ≤ R^3*B*M := by
    exact (Nat.le_mul_of_pos_right _ hb).trans (Nat.le_mul_of_pos_right _ hM)
  have h₆ : 5*R^3 ≤ R^6 := by
    rw [show (6:ℕ) = 3+3 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ ((show 5 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left hR _))
  nlinarith only [h₁,h₅,Nat.mul_le_mul_left B h₄,Nat.mul_le_mul_right (B*M) h₆]

namespace Window
variable {g n m B : ℕ}

theorem capacity (hn : 0 < n) (hb : 0 < B)
    (h : log B ≤ 2035948124040 * scale n) :
    B ≤ radix n ^ 460000000000 := by
  have hp := scale_pos hn
  have h₃ := log_le_log (by norm_num : (0:ℝ) < 2^3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
  rw [log_pow,log_pow] at h₃
  push_cast at h₃
  have h3 := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) n)
  have ht : (B:ℝ) ≤ ((3:ℝ)^(3*n))^460000000000 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow]
    push_cast
    unfold scale at *
    linarith
  unfold radix
  exact_mod_cast ht

theorem index_room (w : Window g n m) (hb : 0 < B)
    (h : log B ≤ 2035948124040 * scale n) :
    (2^(50*n))^6 * B * radix n^m ≤ g := by
  have hg : 0 < g := by have := w.genus; omega
  have he : ((2:ℝ)^(50*n))^6 * B * ((3:ℝ)^(3*n))^m ≤ g := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow,log_pow]
    push_cast
    have hw := w.fit
    have hp := scale_pos w.positive
    unfold scale at *
    linarith
  unfold radix
  exact_mod_cast he

theorem cost (w : Window g n m) (hb : 0 < B) (h : log B ≤ 2035948124040 * scale n) :
    m+1 + 460000000000*radix n +
      B*(2*radix n * (∑ i : Fin (m+1), radix n^i.val * cofactor n i) +
        radix n^m * (460000000000*(2*radix n))) ≤ g := by
  have hn := w.positive
  have hr : 2^50 ≤ (2:ℕ)^(50*n) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : (5:ℕ)^(3*n) ≤ 2^(50*n) := by
    apply (Nat.pow_le_pow_left (show 5 ≤ 2^3 by decide) (3*n)).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₅ : radix n ≤ 2^(50*n) := (Nat.pow_le_pow_left (by decide : 3 ≤ 5) _).trans h₃
  refine (slot_cost (by omega) hb (by unfold radix; positivity) ?_ (by omega) h₅ h₃
    (weight_sum m n)).trans (w.index_room hb h)
  have := w.level_size.2
  omega

end Window
end Transfer
