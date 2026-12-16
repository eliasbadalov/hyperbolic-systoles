import EveryGenus37.Assembly
import EveryGenus37.SlitPlacement
import EveryGenus37.Primary

namespace EveryGenus37
open Filter Bounds Density

/-- A divisor of the intended index suffices. The extra degree is
realized on the already torsion-free marked donor. -/
theorem complete_index {a A : ℕ} {L : ℝ} (hA : 0 < A) (h : a ∣ A)
    (hL : 0 < L) (X : Surface (a+1)) (hx : L ≤ sys X) :
    ∃ Y : Surface (A+1), L ≤ sys Y := by
  obtain ⟨d,rfl⟩ := h
  have hh := Nat.pos_of_mul_pos_right hA
  rw [mul_comm]
  exact cover_at hh hL X hx d (Nat.pos_of_mul_pos_left hA)

theorem target_of_native (native : ∀ᶠ g : ℕ in atTop, NativeAt g)
    (sew : SlitSewing) : Target :=
  target_of_inputs native Slit.placement_at sew

/-- Read back the integer target independently of the working definitions. -/
theorem readback : Target ↔
    ∃ g₀ : ℕ, ∀ g : ℤ, max (2 : ℤ) (g₀ : ℤ) ≤ g →
      ∃ X : Density.Surface g.toNat, Density.sys X >
        ((4 : ℝ)/3 + 37/10000) * Real.log (g : ℝ) := Iff.rfl

end EveryGenus37
