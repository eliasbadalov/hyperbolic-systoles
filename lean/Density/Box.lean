import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.Linarith

open NumberField Module Finset
open scoped NumberField
namespace Density
open scoped Classical

/-- The open box input in Split §3. Shifting the center handles every
translate, including a prescribed class modulo the difference ideal. -/
def IdealBoxInput : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E]
    (I : Ideal (𝓞 E)), I ≠ ⊥ →
    ∀ c w : (E →+* ℂ) → ℝ, (∀ σ, 0 < w σ) →
    2 * (4 : ℝ) ^ finrank ℚ E * (discr E).natAbs * I.absNorm < ∏ σ, w σ →
    ∃ y : 𝓞 E, y ∈ I ∧ ∀ σ : E →+* ℂ, |(σ y).re - c σ| < w σ

theorem choose_level (box : IdealBoxInput) {E : Type} [Field E] [NumberField E]
    [IsTotallyReal E] (D : ℕ) (hD : D ≠ 0) (m₀ : 𝓞 E)
    (b : (E →+* ℂ) → ℝ) (hb : ∀ σ, 0 < b σ)
    (vol : 2 * (4 : ℝ) ^ finrank ℚ E * (discr E).natAbs *
      (2 * (D:ℝ)^3) ^ finrank ℚ E < ∏ σ, b σ / 2) :
    ∃ m : 𝓞 E, 2 * (D : 𝓞 E)^2 ∣ m - m₀ ∧
      ∀ σ : E →+* ℂ, b σ < (σ (((D : 𝓞 E)*m : 𝓞 E) : E)).re ∧
        (σ (((D : 𝓞 E)*m : 𝓞 E) : E)).re < 2*b σ := by
  let I := Ideal.span {((2*D^3 : ℕ) : 𝓞 E)}
  let N₀ : 𝓞 E := D*m₀
  have hI : I ≠ ⊥ := by
    unfold I
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast (show 2*D^3 ≠ 0 by positivity)
  have hv : 2 * (4 : ℝ) ^ finrank ℚ E * (discr E).natAbs * I.absNorm <
      ∏ σ, b σ / 2 := by
    unfold I
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
    push_cast
    exact vol
  obtain ⟨y, hy, hbox⟩ := box E I hI (fun σ => 3*b σ/2 - (σ N₀).re)
    (fun σ => b σ/2) (fun σ => half_pos (hb σ)) hv
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hy
  push_cast at hx
  refine ⟨m₀ + 2 * (D:𝓞 E)^2 * x, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  · have heq : (D:𝓞 E) * (m₀ + 2 * (D:𝓞 E)^2 * x) = N₀ + y := by
      rw [hx]
      unfold N₀
      ring
    intro σ
    rw [heq]
    have h := abs_lt.mp (hbox σ)
    change b σ < (σ ((N₀:E) + y)).re ∧ (σ ((N₀:E) + y)).re < 2*b σ
    rw [map_add, Complex.add_re]
    constructor <;> linarith

/-- Packing step for a bounded finite piece of the scaled dual. A
coordinate strip is indexed by the floor of the normalized coordinate.
All side lengths are strictly positive. -/
theorem strip_packing {α : Type*} (s : Finset α) (coord : α → ℝ)
    (a w : ℝ) (hw : 0 < w) (m : ℕ) (hm : 0 < m)
    (bounds : ∀ x ∈ s, a ≤ coord x ∧ coord x ≤ a+w)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → w / m < |coord x - coord y|) :
    s.card ≤ m := by
  let f (x : α) := min (m-1) ⌊(coord x - a) * m / w⌋₊
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have window (x : α) (hx : x ∈ s) :
      (f x:ℝ)*w ≤ (coord x-a)*m ∧ (coord x-a)*m ≤ ((f x:ℝ)+1)*w := by
    obtain ⟨hl, hu⟩ := bounds x hx
    constructor
    · apply (le_div_iff₀ hw).mp
      refine le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le ?_)
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hl) hm'.le) hw.le
    · unfold f
      rw [Nat.cast_min]
      rcases le_total ((↑(m-1) : ℝ)) (↑⌊(coord x-a)*m/w⌋₊ : ℝ) with h|h
      · rw [min_eq_left h, Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]
        nlinarith
      · rw [min_eq_right h]
        exact ((div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)).le
  have inj : Set.InjOn f s := by
    intro x hx y hy heq
    by_contra hne
    have hx' := window x hx
    have hy' := window y hy
    rw [heq] at hx'
    apply (sep x hx y hy hne).not_ge
    rw [abs_le]
    constructor
    · rw [neg_le, le_div_iff₀ hm']
      nlinarith
    · rw [le_div_iff₀ hm']
      nlinarith
  have sub : s.image f ⊆ range m := by
    intro i hi
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((min_le_left _ _).trans_lt (by omega))
  simpa [card_image_of_injOn inj] using card_le_card sub

end Density
