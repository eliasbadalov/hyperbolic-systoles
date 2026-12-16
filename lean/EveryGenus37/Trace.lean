import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! The relative trace polynomial of B.8 and its norm over a totally real number field. -/

namespace EveryGenus37.Trace

open NumberField NumberField.InfinitePlace Finset

section Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

def P (x : R) : R :=
  let u := x * (x + 3)
  u * (u + 1) * (u + 2)

theorem map_P (φ : R →+* S) (x : R) : φ (P x) = P (φ x) := by
  simp [P, map_ofNat]

/-- The residue field need only distinguish 6 from zero. This excludes the other
roots even though the reduction of the polynomial itself vanishes. -/
theorem detector [IsDomain R] (φ : R →+* S) {x : R} (hx : x ≠ 0)
    (hφ : φ x = 0) (hsix : (6 : S) ≠ 0) : P x ≠ 0 := by
  have aux : (x + 3) * (x * (x + 3) + 1) * (x * (x + 3) + 2) ≠ 0 := by
    intro e
    apply hsix
    have h := congrArg φ e
    simpa [hφ, map_ofNat, show (3 : S) * 2 = 6 by ring] using h
  rw [show P x = x * ((x + 3) * (x * (x + 3) + 1) * (x * (x + 3) + 2)) by
    unfold P
    ring]
  exact mul_ne_zero hx aux

theorem detector_of_char [IsDomain R] (φ : R →+* S) {x : R} (hx : x ≠ 0)
    (hφ : φ x = 0) {p : ℕ} [CharP S p] (hp : 6 < p) : P x ≠ 0 := by
  apply detector φ hx hφ
  have h : (↑(6 : ℕ) : S) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff S p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  simpa using h

end Polynomial

private theorem cubic_small {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 5 / 4) :
    a * |a ^ 2 - 1| ≤ 45 / 64 := by
  rcases le_total a 1 with h | h
  · rw [abs_of_nonpos (show a ^ 2 - 1 ≤ 0 by nlinarith)]
    calc
      _ ≤ a * (2 * (1 - a)) := by
        apply mul_le_mul_of_nonneg_left _ ha
        nlinarith [sq_nonneg (a - 1)]
      _ ≤ 45 / 64 := by nlinarith [sq_nonneg (a - 1 / 2)]
  · rw [abs_of_nonneg (show 0 ≤ a ^ 2 - 1 by nlinarith)]
    calc
      a * (a ^ 2 - 1) ≤ 5 / 4 * (9 / 16) := by
        exact mul_le_mul hu (by nlinarith) (by nlinarith) (by norm_num)
      _ = 45 / 64 := by norm_num

/-- The sharp compact bound includes both endpoints. -/
theorem compact_bound {t : ℝ} (hl : -3 ≤ t) (hr : t ≤ 0) : |P t| ≤ 45 / 64 := by
  let y := t * (t + 3) + 1
  have hy : |y| ≤ 5 / 4 := by
    unfold y
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (t + 3 / 2)]
    · nlinarith
  have e : P t = y * (y ^ 2 - 1) := by unfold P y; ring
  rw [e, abs_mul, ← sq_abs y]
  exact cubic_small (abs_nonneg _) hy

theorem bounded_P {t b : ℝ} (hb : 0 ≤ b) (ht : |t| ≤ b) :
    |P t| ≤ (b * (b + 3) + 2) ^ 3 := by
  have hu : |t * (t + 3)| ≤ b * (b + 3) := by
    rw [abs_mul]
    have h : |t + 3| ≤ b + 3 := by
      have e := abs_add_le t 3
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e
      linarith
    exact mul_le_mul ht h (abs_nonneg _) hb
  let u := t * (t + 3)
  let c := b * (b + 3) + 2
  have h₀ : |u| ≤ c := by unfold u c; linarith
  have h₁ : |u + 1| ≤ c := by
    have h := abs_add_le u 1
    rw [abs_one] at h
    unfold c
    change |u| ≤ _ at hu
    linarith
  have h₂ : |u + 2| ≤ c := by
    have h := abs_add_le u 2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    unfold c
    change |u| ≤ _ at hu
    linarith
  change |u * (u + 1) * (u + 2)| ≤ c ^ 3
  rw [abs_mul, abs_mul, pow_succ, sq]
  have hc := (abs_nonneg _).trans h₀
  exact mul_le_mul (mul_le_mul h₀ h₁ (abs_nonneg _) hc) h₂ (abs_nonneg _) (mul_nonneg hc hc)

section Norm

variable {F : Type*} [Field F] [NumberField F] [IsTotallyReal F]

/-- Signed value at a real place. -/
noncomputable def realVal (w : InfinitePlace F) : 𝓞 F →+* ℝ :=
  (embedding_of_isReal (IsTotallyReal.isReal w)).comp (algebraMap (𝓞 F) F)

theorem norm_lower {x : 𝓞 F} (hx : x ≠ 0) : 1 ≤ ∏ w, |realVal w x| := by
  have h : (1 : ℝ) ≤ |Algebra.norm ℚ (x : F)| := by
    rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)
  rw [← prod_eq_abs_norm] at h
  refine h.trans_eq (prod_congr rfl ?_)
  intro w _
  rw [IsTotallyReal.mult_eq, pow_one, ← Real.norm_eq_abs]
  exact (norm_embedding_of_isReal (IsTotallyReal.isReal w) (x : F)).symm

/-- Uniform in the field and the distinguished place, with the true exponent f-1. -/
theorem norm_bound (w₀ : InfinitePlace F) {t : 𝓞 F} (hp : P t ≠ 0)
    (hc : ∀ w, w ≠ w₀ → -3 ≤ realVal w t ∧ realVal w t ≤ 0) :
    1 ≤ |P (realVal w₀ t)| * ((45 : ℝ) / 64) ^ (Module.finrank ℚ F - 1) := by
  classical
  have he : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    simpa [IsTotallyReal.mult_eq] using (sum_mult_eq (K := F))
  have h := norm_lower hp
  simp_rw [map_P] at h
  rw [← mul_prod_erase _ _ (mem_univ w₀)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  have hprod := prod_le_prod₀ (s := univ.erase w₀)
    (f := fun w => |P (realVal w t)|) (g := fun _ => (45 : ℝ) / 64)
    (fun _ _ => abs_nonneg _) (fun w hw => by
      obtain ⟨hl, hr⟩ := hc w (mem_erase.mp hw).1
      exact compact_bound hl hr)
  rw [prod_const, card_erase_of_mem (mem_univ w₀), card_univ, he] at hprod
  exact hprod

/-- A numerical degree threshold depends only on the requested real lower bound. -/
theorem escape_threshold (b : ℝ) (hb : 0 ≤ b) :
    ∃ f₀ : ℕ, ∀ f : ℕ, f₀ ≤ f → ∀ t : ℝ,
      1 ≤ |P t| * ((45 : ℝ) / 64) ^ (f - 1) → b < |t| := by
  let c := (b * (b + 3) + 2) ^ 3
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hc)
    (show (45 : ℝ) / 64 < 1 by norm_num)
  refine ⟨m + 1, fun f hf t h => ?_⟩
  by_contra! ht
  have hq : ((45 : ℝ) / 64) ^ (f - 1) ≤ ((45 : ℝ) / 64) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hlt := (lt_div_iff₀ hc).mp (hq.trans_lt hm)
  rw [mul_comm] at h
  exact (not_lt_of_ge (h.trans (mul_le_mul_of_nonneg_left (bounded_P hb ht) (by positivity)))) hlt

/-- A convenient degree threshold for the split trace estimate. -/
theorem escape_six (w₀ : InfinitePlace F) {t : 𝓞 F} (hp : P t ≠ 0)
    (hc : ∀ w, w ≠ w₀ → -3 ≤ realVal w t ∧ realVal w t ≤ 0)
    (hf : 40 ≤ Module.finrank ℚ F) : 6 < |realVal w₀ t| := by
  have h := norm_bound w₀ hp hc
  by_contra! ht
  have hq : ((45 : ℝ) / 64) ^ (Module.finrank ℚ F - 1) ≤ ((45 : ℝ) / 64) ^ 39 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hu := h.trans (mul_le_mul (bounded_P (by norm_num : (0 : ℝ) ≤ 6) ht) hq (by positivity) (by norm_num))
  norm_num at hu

end Norm

end EveryGenus37.Trace
