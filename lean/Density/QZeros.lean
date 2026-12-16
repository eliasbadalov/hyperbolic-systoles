import Density.QFibres
import Density.QGauss

open Finset Density.Quat
open scoped Classical
noncomputable section
namespace Density.Fourier

variable {R : Type} [CommRing R] {a b : R}

def components (a b : R) : Q a b ≃ R × R × R × R where
  toFun x := (x.re,x.imI,x.imJ,x.imK)
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype R]

theorem character_sum [Fintype (Q a b)] (ha : a = -1) (ψ : AddChar R ℂ) :
    ∑ x : Q a b, ψ (nrd x) = quadratic ψ 1 ^ 2 * quadratic ψ (-b) ^ 2 := by
  rw [← (components a b).symm.sum_comp (fun x => ψ (nrd x))]
  simp only [Fintype.sum_prod_type]
  have he (x y z w : R) :
      ψ (nrd ((components a b).symm (x,y,z,w))) =
      ψ (1*x^2) * (ψ (1*y^2) * (ψ (-b*z^2) * ψ (-b*w^2))) := by
    rw [nrd_eq,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
    simp only [components,Equiv.coe_fn_symm_mk,ha]
    congr 1
    ring
  simp_rw [he,← mul_sum]
  simp_rw [← sum_mul]
  unfold quadratic
  ring

def count (ψ : AddChar R ℂ) (c : R) := Nat.card {d : R // 2*c*d ∈ radical ψ}

theorem zero_count (ha : a = -1) (b : R) :
    Nat.card (Zeros a b) ≤ Fintype.card R * ∑ ψ : AddChar R ℂ, count ψ 1 * count ψ (-b) := by
  let := Fintype.ofEquiv (R × R × R × R) (components a b).symm
  let D := Fintype.card R
  have he : (Nat.card (Zeros a b) : ℂ) * D =
      ∑ ψ : AddChar R ℂ, ∑ x : Q a b, ψ (nrd x) := by
    rw [sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite]
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hl := (norm_sum_le univ (fun ψ : AddChar R ℂ => ∑ x : Q a b, ψ (nrd x)))
  rw [← he,norm_mul,Complex.norm_natCast,Complex.norm_natCast] at hl
  have h (ψ : AddChar R ℂ) :
      ‖∑ x : Q a b, ψ (nrd x)‖ ≤
      ((D:ℝ)*count ψ 1) * ((D:ℝ)*count ψ (-b)) := by
    rw [character_sum ha,norm_mul,norm_pow,norm_pow]
    exact mul_le_mul (quadratic_le _ _) (quadratic_le _ _) (by positivity) (by positivity)
  have hd : (0:ℝ) < D := by exact_mod_cast Fintype.card_pos
  suffices (Nat.card (Zeros a b) : ℝ) ≤
      D * ∑ ψ : AddChar R ℂ, (count ψ 1:ℝ) * count ψ (-b) by exact_mod_cast this
  apply (mul_le_mul_iff_left₀ hd).mp
  refine (hl.trans (sum_le_sum (fun i _ => h i))).trans_eq ?_
  rw [mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => by ring

end Density.Fourier
