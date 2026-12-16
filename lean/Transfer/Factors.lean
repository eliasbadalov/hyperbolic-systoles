import Transfer.Signed
import Mathlib.Data.Nat.GCD.BigOperators

open Density NumberField Finset Module
open scoped NumberField
namespace Transfer

def extra (i j : ℕ) := 15 * 3^i * 5^j

theorem extra_lb (i j : ℕ) : 3^i * 5^j ≤ extra i j := by
  rw [extra,mul_assoc]
  exact Nat.le_mul_of_pos_left _ (by decide)

theorem avoids_markers {a : ℕ} (s : Primes.Lists a) (i j : ℕ) :
    s.level.Coprime (extra i j) := by
  apply Nat.Coprime.prod_left
  intro k hk
  apply Nat.Coprime.prod_left
  intro p hp
  have hkr := mem_range.mp hk
  have hl := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by have := (width_bounds hkr).1; omega : 30 ≤ width k - 1)).trans_lt (s.spec k hkr p hp).2.1
  have h (n : ℕ) (hn : 0 < n) (hu : n ≤ 15) : p.Coprime n :=
    (s.spec k hkr p hp).1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn (by omega))
  exact ((h 15 (by decide) le_rfl).mul_right ((h 3 (by decide) (by decide)).pow_right i)).mul_right
    ((h 5 (by decide) (by decide)).pow_right j)

theorem avoids_multiplier {R : Type} [CommRing R] {b m : R} (h : IsCoprime m (b*15)) (i j : ℕ) :
    IsCoprime (extra i j : R) m := by
  have h₁ := h.of_mul_right_right.symm
  have h₂ : IsCoprime ((3:R)*5) m := by norm_num; exact h₁
  unfold extra
  push_cast
  exact (h₁.mul_left h₂.of_mul_left_left.pow_left).mul_left h₂.of_mul_left_right.pow_left

namespace Congruence

variable {E : Type} [Field E] [NumberField E]
variable {a b : 𝓞 E} {G : Type} [Group G]

def level (f : G →* Density.Quat.Ones a b) (i j : ℕ) :=
  (principal a b (extra i j : 𝓞 E)).comap f

theorem level_index (f : G →* Density.Quat.Ones a b) (hf : ∀ x, f x ∈ principal a b 15)
    (i j : ℕ) :
    (level f i j).index ∣ (3^(3 * finrank ℚ E))^i * (5^(3 * finrank ℚ E))^j := by
  have hr : f.range ≤ principal a b 15 := by rintro _ ⟨x,rfl⟩; exact hf x
  rw [level,Subgroup.index_comap,extra]
  push_cast
  exact integer_levels _ hr i j

theorem level_refine (f : G →* Density.Quat.Ones a b) {i m : ℕ} (hi : i ≤ m)
    (K : Subgroup G) (hk : K ≤ level f (m-i) 0) :
    (level f m 0).relIndex K ∣ (3^(3 * finrank ℚ E))^i := by
  have hh := Subgroup.map_le_iff_le_comap.mpr hk
  rw [level,Subgroup.relIndex_comap]
  unfold extra at *
  push_cast at *
  simp only [mul_one] at hh ⊢
  have he : (15:𝓞 E)*3^m = 15*3^(m-i)*3^i := by
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hi]
  have hc := powers_dvd (K.map f) (by norm_num : (15:𝓞 E)*3^(m-i) ≠ 0)
    (dvd_mul_of_dvd_left (show (3:𝓞 E) ∣ 15 from ⟨5,by norm_num⟩) _)
    ⟨1,-1,by ring⟩ hh i
  rw [he,← residue_size E 3]
  push_cast
  exact hc

end Congruence
end Transfer
