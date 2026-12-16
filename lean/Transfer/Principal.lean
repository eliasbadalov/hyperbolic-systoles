import Density.QUnits
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.LinearCombination

noncomputable section
open Density.Quat
namespace Transfer.Congruence

variable {R : Type} [CommRing R] {a b t : R}

abbrev Residue (t : R) := R ⧸ Ideal.span {t}
abbrev red (t : R) := Ideal.Quotient.mk (Ideal.span {t})

def principal (a b t : R) : Subgroup (Ones a b) :=
  (intoUnits (red t) a b).ker

theorem red_zero {x : R} : red t x = 0 ↔ t ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem mem {x : Ones a b} :
    x ∈ principal a b t ↔ ∃ z : Q a b, x.val = 1 + t • z := by
  change intoUnits (red t) a b x = 1 ↔ _
  rw [← Units.val_inj]
  change changeRing (red t) a b x.val = 1 ↔ _
  rw [← sub_eq_zero,← map_one (changeRing (red t) a b),← map_sub]
  generalize hx : x.val - 1 = y
  have h : x.val = 1 + y := by rw [← hx]; abel
  rw [h]
  constructor
  · intro he
    obtain ⟨w,hw⟩ := red_zero.mp (show red t y.re = 0 from congrArg QuaternionAlgebra.re he)
    obtain ⟨i,hi⟩ := red_zero.mp (show red t y.imI = 0 from congrArg QuaternionAlgebra.imI he)
    obtain ⟨j,hj⟩ := red_zero.mp (show red t y.imJ = 0 from congrArg QuaternionAlgebra.imJ he)
    obtain ⟨k,hk⟩ := red_zero.mp (show red t y.imK = 0 from congrArg QuaternionAlgebra.imK he)
    refine ⟨⟨w,i,j,k⟩,congrArg (1 + ·) ?_⟩
    exact QuaternionAlgebra.ext hw hi hj hk
  · rintro ⟨z,hz⟩
    rw [add_left_cancel hz]
    ext <;> simp [changeRing,red_zero.mpr (dvd_refl t)]

theorem anti {s : R} (h : s ∣ t) : principal a b t ≤ principal a b s := by
  intro x hx
  obtain ⟨z,hz⟩ := mem.mp hx
  obtain ⟨u,rfl⟩ := h
  exact mem.mpr ⟨u • z,by rw [hz,mul_smul]⟩

theorem norm_expansion (t : R) (z : Q a b) :
    nrd (1 + t • z) = 1 + t * (2*z.re + t * nrd z) := by
  simp [nrd_eq]
  ring

theorem trace_depth {x : Ones a b} (hx : x ∈ principal a b t) :
    t^2 ∣ 2*x.val.re - 2 := by
  obtain ⟨z,hz⟩ := mem.mp hx
  have he := norm_one x
  rw [hz,norm_expansion] at he
  refine ⟨-nrd z,?_⟩
  rw [hz]
  simp only [QuaternionAlgebra.re_add,QuaternionAlgebra.re_one,QuaternionAlgebra.re_smul,
    smul_eq_mul]
  linear_combination he

end Transfer.Congruence
