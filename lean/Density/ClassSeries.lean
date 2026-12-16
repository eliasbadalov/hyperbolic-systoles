import Density.EulerLimit
import Density.LPole
import Density.DualPair

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]

def coeff (χ : SignChar (Cl K)) : Id K →* ℝ :=
  (Units.coeHom ℝ).comp (χ.comp ClassGroup.mk0)

def term (χ : SignChar (Cl K)) (s : ℝ) : Id K →* ℝ :=
  coeff χ * wt s

def series (χ : SignChar (Cl K)) (s : ℝ) := ∑' I, term χ s I

theorem coeff_sign (χ : SignChar (Cl K)) (I : Id K) : coeff χ I = 1 ∨ coeff χ I = -1 :=
  signs χ _

theorem coeff_mul (χ ψ : SignChar (Cl K)) (I : Id K) :
    coeff (χ * ψ) I = coeff χ I * coeff ψ I := rfl

theorem term_eval (χ : SignChar (Cl K)) (s : ℝ) (I : Id K) :
    term χ s I = coeff χ I * wt s I := rfl

theorem term_abs (χ : SignChar (Cl K)) (s : ℝ) (I : Id K) :
    ‖term χ s I‖ = wt s I := by
  rw [term_eval,Real.norm_eq_abs,abs_mul,abs_of_pos (wt_pos s I)]
  rcases coeff_sign χ I with h|h <;> simp [h]

theorem summable_term (χ : SignChar (Cl K)) {s : ℝ} (hs : 1 < s) :
    Summable (term χ s) := (summable_wt hs).of_norm_bounded fun I => (term_abs χ s I).le

theorem prod_term (χ : SignChar (Cl K)) {s : ℝ} (hs : 1 < s) :
    HasProd (ep (term χ s)) (series χ s) := euler_prod (summable_term χ hs)

theorem wt_lt {s : ℝ} (hs : 1 < s) (P : Pr K) : wt s (pid P) < 1 := by
  have hn : 1 < P.asIdeal.absNorm := by
    have h0 := mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot
    have h1 := mt Ideal.absNorm_eq_one_iff.mp P.isPrime.ne_top
    omega
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn) (by linarith : -s < 0)

theorem ep_pos {s : ℝ} (hs : 1 < s) (P : Pr K) : 0 < ep (wt s) P :=
  inv_pos.mpr (sub_pos.mpr (wt_lt hs P))

theorem series_one (K : Type) [Field K] [NumberField K] (s : ℝ) :
    series (1 : SignChar (Cl K)) s = z K s := by
  apply tsum_congr
  intro I
  rw [term_eval,show coeff (1 : SignChar (Cl K)) I = 1 from rfl,one_mul]

/-- Boundedness at the edge of absolute convergence, for ideal-class
characters of order two. -/
def ClassBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K],
    ∀ χ : SignChar (Cl K), χ ≠ 1 → ∃ C : ℝ, 0 < C ∧
      ∀ s : ℝ, 1 < s → s ≤ 2 → |series χ s| ≤ C

end Density.Norms
