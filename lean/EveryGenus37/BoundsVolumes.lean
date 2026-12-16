import EveryGenus37.BoundsRows
import EveryGenus37.BoundsSpacing

/-! Checking all the one- and two-slot moduli, with fixed reserves
and optional reduction modulo 6. -/
noncomputable section
namespace EveryGenus37.Bounds
open Density.Box NumberField Module Filter Finset
open scoped NumberField
set_option exponentiation.threshold 512

variable {E A : Type} [Field E] [NumberField E] [CommRing A] [Fintype A]

theorem slot_norm (f : 𝓞 E →+* A) (hf : Function.Surjective f) (h : RingBounds A) :
    0 < (RingHom.ker f).absNorm ∧ (RingHom.ker f).absNorm ≤ 2 ^ 216 := by
  have heq : (RingHom.ker f).absNorm = Fintype.card A :=
    (Nat.card_congr (RingHom.quotientKerEquivOfSurjective hf).toEquiv).trans
      Nat.card_eq_fintype_card
  obtain ⟨m,_,_,hm,hu,_,hs,_⟩ := h
  have hle : (Fintype.card A : ℝ) ≤ 2 ^ 216 := by
    rw [hs, show (216 : ℕ) = 108 * 2 by decide, pow_mul]
    exact pow_le_pow_left₀ hm.le hu _
  rw [heq]
  exact ⟨Fintype.card_pos,by exact_mod_cast hle⟩

def AllSpaced (w : Place E → ℝ) (J : Ideal (𝓞 E)) : Prop :=
  ∀ U : Ideal (𝓞 E), 0 < U.absNorm → U.absNorm ≤ 2 ^ 432 → spaced w (J * U)

theorem volume_threshold (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = n →
      ∀ (w : Place K → ℝ) (J : Ideal (𝓞 K)) (R v : ℝ),
      0 < J.absNorm → (J.absNorm : ℝ) ≤ C * 6 ^ n →
      ((discr K).natAbs : ℝ) ≤ 2 ^ ((n : ℝ) * R) →
      R + 20 ≤ v → (2 : ℝ) ^ ((n : ℝ) * v) / 4000 ^ n ≤ ∏ i, w i →
      AllSpaced w J := by
  filter_upwards [spacing_six C] with n h
  intro K _ _ e w J R v hj hj' hD hv hw U hu hu'
  have hd := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hp : 0 < (J * U).absNorm := by rw [map_mul]; exact Nat.mul_pos hj hu
  refine ⟨mt Ideal.absNorm_eq_zero_iff.mpr hp.ne', ?_⟩
  rw [e]
  apply h _ _ _ _ _ hv hw (by positivity) hD (by exact_mod_cast hp)
  rw [map_mul, Nat.cast_mul]
  have huR : (U.absNorm : ℝ) ≤ 2 ^ 432 := by exact_mod_cast hu'
  exact (mul_le_mul hj' huR (by positivity) ((Nat.cast_nonneg _).trans hj')).trans_eq (by ring)

theorem AllSpaced.base {w : Place E → ℝ} {J : Ideal (𝓞 E)} (h : AllSpaced w J) :
    spaced w J := by
  simpa using h 1 (by simp) (by simp)

theorem AllSpaced.one {w : Place E → ℝ} {J : Ideal (𝓞 E)} (h : AllSpaced w J)
    (f : 𝓞 E →+* A) (hf : Function.Surjective f) (ha : RingBounds A) :
    spaced w (J * RingHom.ker f) :=
  h _ (slot_norm f hf ha).1 ((slot_norm f hf ha).2.trans (by norm_num))

theorem AllSpaced.two {w : Place E → ℝ} {J : Ideal (𝓞 E)} (h : AllSpaced w J)
    (f g : 𝓞 E →+* A) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (ha : RingBounds A) :
    spaced w (J * (RingHom.ker f * RingHom.ker g)) := by
  obtain ⟨a,b⟩ := slot_norm f hf ha
  obtain ⟨c,d⟩ := slot_norm g hg ha
  apply h
  · rw [map_mul]; exact Nat.mul_pos a c
  · rw [map_mul]
    exact (Nat.mul_le_mul b d).trans (by norm_num)

end EveryGenus37.Bounds
