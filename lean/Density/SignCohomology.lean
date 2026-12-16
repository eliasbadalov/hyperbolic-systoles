import Density.Relators
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

noncomputable section
namespace Density.Tower
open GS groupCohomology

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def eps (L : Type) [Field L] (x : F₂) : Lˣ := if x = 0 then 1 else -1

@[simp] theorem eps_zero : eps L 0 = 1 := by simp [eps]
@[simp] theorem eps_one : eps L 1 = -1 := by simp [eps]

theorem binary (x : F₂) : x = 0 ∨ x = 1 := by revert x; decide

theorem eps_inj [CharZero L] : Function.Injective (eps L) := by
  have hn : (1 : Lˣ) ≠ -1 := by
    intro h
    have hh : (1:L) = -1 := congrArg Units.val h
    exact two_ne_zero (α := L) (by rw [show (2:L) = 1+1 by norm_num]; exact eq_neg_iff_add_eq_zero.mp hh)
  intro x y h
  rcases binary x with rfl|rfl <;> rcases binary y with rfl|rfl <;> simp_all

theorem eps_add (x y : F₂) : eps L (x+y) = eps L x * eps L y := by
  have he : (1:F₂)+1 = 0 := by decide
  rcases binary x with rfl|rfl <;> rcases binary y with rfl|rfl <;> simp [he]

theorem eps_sub (x y : F₂) : eps L (x-y) = eps L x / eps L y := by
  rw [eq_div_iff_mul_eq',← eps_add,sub_add_cancel]

theorem eps_sq (x : F₂) : eps L x ^ 2 = 1 := by
  rcases binary x with rfl|rfl <;> simp

theorem eps_of_sq {x : Lˣ} (h : x^2 = 1) : ∃ b, eps L b = x := by
  have h' : (x:L)^2 = 1 := by simpa using congrArg Units.val h
  rcases sq_eq_one_iff.mp h' with he|he
  · exact ⟨0,by rw [eps_zero]; exact Units.ext he.symm⟩
  · exact ⟨1,by rw [eps_one]; exact Units.ext he.symm⟩

theorem eps_smul (g : L ≃ₐ[k] L) (x : F₂) : g • eps L x = eps L x := by
  apply Units.ext
  rcases binary x with rfl|rfl <;> simp [AlgEquiv.smul_units_def]

/-- A splitting of the sign cocycle in the multiplicative group of L. -/
def SplitsSign (α : (L ≃ₐ[k] L) → (L ≃ₐ[k] L) → F₂)
    (c : (L ≃ₐ[k] L) → Lˣ) : Prop :=
  ∀ g h, (g • c h) * c g = eps L (α g h) * c (g*h)

def Invariant (k : Type) [Field k] [Algebra k L] (x : Lˣ) : Prop :=
  ∀ g : L ≃ₐ[k] L, IsSquare (g • x / x)

def Same (k : Type) [Field k] [Algebra k L] (x y : Lˣ) : Prop :=
  ∃ b : Lˣ, ∀ g : L ≃ₐ[k] L, g • (x / y / b^2) = x / y / b^2

variable {α β : (L ≃ₐ[k] L) → (L ≃ₐ[k] L) → F₂} {c d : (L ≃ₐ[k] L) → Lˣ}

theorem extract_root [FiniteDimensional k L] (h : SplitsSign α c) :
    ∃ x : Lˣ, ∀ g, g • x / x = c g ^ 2 := by
  apply isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units (fun g => c g ^ 2)
  intro g t
  change c (g*t)^2 = g • (c t ^ 2) * c g ^ 2
  rw [smul_pow',← mul_pow,h,mul_pow,eps_sq,one_mul]

theorem detect [CharZero L] {x y : Lˣ} (hc : SplitsSign α c) (hd : SplitsSign β d)
    (hx : ∀ g, g • x / x = c g ^ 2) (hy : ∀ g, g • y / y = d g ^ 2)
    (h : Same k x y) : Coboundary (α-β) := by
  obtain ⟨b,hb⟩ := h
  let v := fun g : L ≃ₐ[k] L => c g / d g / (g • b / b)
  have hv (g) : v g ^ 2 = 1 := by
    unfold v
    rw [div_pow,div_pow,← hx,← hy,div_pow]
    have he := hb g
    rw [smul_div',smul_div',smul_pow'] at he
    calc
      _ = (g • x / g • y / (g • b)^2) / (x/y/b^2) := by
        apply Units.ext
        simp only [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val]
        field_simp
        
      _ = 1 := div_eq_one.mpr he
  choose z hz using fun g => eps_of_sq (hv g)
  refine ⟨z,fun g t => eps_inj (L := L) ?_⟩
  change eps L (α g t - β g t) = _
  rw [eps_sub,eps_sub,eps_add,← eps_smul g (z t),hz,hz,hz]
  unfold v
  rw [smul_div',smul_div',smul_div',← mul_smul]
  rw [show eps L (α g t) = (g • c t) * c g / c (g*t) from
        (eq_div_iff_mul_eq'.mpr (hc g t).symm),
      show eps L (β g t) = (g • d t) * d g / d (g*t) from
        (eq_div_iff_mul_eq'.mpr (hd g t).symm)]
  apply Units.ext
  simp only [Units.val_div_eq_div_val,Units.val_mul]
  field_simp
  

end Density.Tower

namespace Density.Tower
open GS

variable (k L : Type) [Field k] [Field L] [Algebra k L]

def SignSplitting : Prop :=
  ∀ α : (L ≃ₐ[k] L) → (L ≃ₐ[k] L) → F₂, Cocycle α → ∃ c, SplitsSign α c

def InvariantBound (n : ℕ) : Prop :=
  ∀ (A : Type) [Finite A] (f : A → Lˣ),
    (∀ a, Invariant k (f a)) → (∀ a b, Same k (f a) (f b) → a = b) → Nat.card A ≤ 2 ^ n

/-- Invariant squareclasses modulo base squareclasses detect the
central two-cocycles once their signs split over L. -/
theorem central_from_squareclasses [CharZero L] [FiniteDimensional k L] {n : ℕ}
    (hs : SignSplitting k L) (hb : InvariantBound k L n) : CentralBound (L ≃ₐ[k] L) n := by
  intro A hA f hf hi
  choose c hc using fun i => hs (f i) (hf i)
  choose x hx using fun i => extract_root (hc i)
  refine hb A x (fun i g => ⟨c i g,by rw [hx,pow_two]⟩) ?_
  intro i j he
  exact hi i j (detect (hc i) (hc j) (hx i) (hx j) he)

end Density.Tower
