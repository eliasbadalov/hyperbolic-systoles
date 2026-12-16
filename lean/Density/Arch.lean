import Density.Conjugates
import Density.Margin

open NumberField
noncomputable section
namespace Density

def cutoff (n : ℕ) : ℝ := Real.exp ((L:ℝ) * scale n / 2)
def smallBound : ℝ := 4 / ((2:ℝ)^B)^2

theorem cutoff_one {n : ℕ} (hn : 0 < n) : 1 ≤ cutoff n :=
  Real.one_le_exp_iff.mpr (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (scale_pos hn).le)
    (by norm_num))

theorem small_margin : ((2:ℝ)^(2*F)) * smallBound = 1/16 := by
  unfold smallBound B
  rw [pow_add, mul_pow, ← pow_mul, mul_comm F 2]
  have h : (2:ℝ)^(2*F) ≠ 0 := by positivity
  field_simp
  ring

theorem small_lt : smallBound < 1 := by
  have h : (1:ℝ) ≤ 2^(2*F) := one_le_pow₀ (by norm_num)
  have hs : 0 ≤ smallBound := by unfold smallBound; positivity
  have he := mul_le_mul_of_nonneg_right h hs
  rw [small_margin, one_mul] at he
  linarith

theorem scale_small {D j : ℕ} (h : D^2 * 2^j ≤ 2^(2*F)) {z : ℝ} (hz : z ≤ smallBound) :
    (D:ℝ)^2 * ((2:ℝ)^j * z) < 1 := by
  have hc : (D:ℝ)^2 * 2^j ≤ (2:ℝ)^(2*F) := by exact_mod_cast h
  have hs : 0 ≤ smallBound := by unfold smallBound; positivity
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans_lt ?_
  refine (mul_le_mul_of_nonneg_right hc hs).trans_lt ?_
  rw [small_margin]
  norm_num

theorem scaled_coordinate (x z N : ℂ) (t : ℝ) (ht : 1 ≤ t)
    (he : z*N^2 = x-2) (hx : ‖x‖ ≤ 2*t) (hN : t * ((2:ℝ)^B)^2 ≤ ‖N‖^2) :
    ‖z‖ ≤ smallBound := by
  have h := congrArg norm he
  rw [norm_mul, norm_pow] at h
  have hu : ‖x-2‖ ≤ 2*t+2 := (norm_sub_le x _).trans
    (add_le_add hx (by norm_num : ‖(2:ℂ)‖ ≤ 2))
  have h' := mul_le_mul_of_nonneg_left hN (norm_nonneg z)
  apply (le_div_iff₀ (by positivity : (0:ℝ) < ((2:ℝ)^B)^2)).mpr
  apply (mul_le_mul_iff_left₀ (by linarith : (0:ℝ) < t)).mp
  linarith

theorem all_embeddings_small {E : Type*} [Field E] [NumberField E]
    (σ : E →+* ℂ) (x z N : E) {n : ℕ} (hn : 0 < n)
    (he : z*N^2 = x-2)
    (h₁ : cutoff n * ((2:ℝ)^B)^2 ≤ ‖σ N‖^2)
    (h₂ : ∀ φ : E →+* ℂ, φ ≠ σ → (2:ℝ)^B ≤ ‖φ N‖ ∧ ‖φ x‖ ≤ 2)
    (hx : ‖σ x‖ ≤ 2*cutoff n) : house z ≤ smallBound := by
  apply (canonicalEmbedding.norm_le_iff _ _).mpr
  intro φ
  have he' := congrArg φ he
  rw [map_mul, map_pow, map_sub, map_ofNat] at he'
  by_cases hφ : φ = σ
  · subst φ
    exact scaled_coordinate _ _ _ _ (cutoff_one hn) he' hx h₁
  · obtain ⟨hN,hu⟩ := h₂ φ hφ
    exact scaled_coordinate _ _ _ 1 le_rfl he' (by simpa using hu)
      (by rw [one_mul]; exact pow_le_pow_left₀ (by positivity) hN _)

theorem norm_one_rigidity {Q : Type*} [Ring Q] [NoZeroDivisors Q] (y : Q)
    (h : y^2 - 2*y + 1 = 0) : y = 1 := by
  have h' : (y-1)*(y-1) = 0 := by
    rw [sub_mul, mul_sub, mul_one, one_mul]
    rw [pow_two, two_mul] at h
    convert h using 1
    abel
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').elim id id)

end Density
