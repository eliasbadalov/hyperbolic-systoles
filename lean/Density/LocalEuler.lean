import Density.ClassSeries
import Density.EulerFibres

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]
variable {M : Type} [Field M] [NumberField M] [Algebra K M] [IsGalois K M]

theorem split_code (P : Pr K) (hf : inertia M P = 1)
    {χ : SignChar (Cl K)} (hχ : ∀ y, χ (normCl K M y) = 1) :
    coeff χ (pid P) = 1 := by
  let _ : Algebra (FractionRing (𝓞 K)) (FractionRing (𝓞 M)) := FractionRing.liftAlgebra _ _
  obtain ⟨Q,hQ,hqp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) P.asIdeal
  let J : Id M := ⟨Q,mem_nonZeroDivisors_iff_ne_zero.mpr (Ideal.IsMaximal.ne_bot_of_isIntegral_int _)⟩
  have he : rel K J = pid P := by
    apply Subtype.ext
    change Ideal.relNorm (𝓞 K) Q = P.asIdeal
    unfold inertia at hf
    rw [Ideal.relNorm_eq_pow_of_isMaximal Q P.asIdeal,
      ← Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal Q (M ≃ₐ[K] M),hf,pow_one]
  have h := hχ (ClassGroup.mk0 J)
  rw [norm_mk,he] at h
  exact congrArg Units.val h

theorem inert_compare {x u v : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    ((1 - x^2)⁻¹)^2 ≤ (1 - x)⁻¹ * (1 - u*x)⁻¹ * (1 - v*x)⁻¹ * (1 - u*v*x)⁻¹ := by
  have h : (1 - x^2)⁻¹ = (1-x)⁻¹ * (1+x)⁻¹ := by
    rw [← mul_inv,show (1-x)*(1+x) = 1-x^2 by ring]
  rw [h]
  have h1 : 0 < 1-x := by linarith
  have h2 : 0 < 1+x := by linarith
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    simp only [one_mul,neg_mul,neg_neg,sub_neg_eq_add]
  · have hi : (1+x)⁻¹ ≤ (1-x)⁻¹ := (inv_le_inv₀ h2 h1).mpr (by linarith)
    calc
      _ ≤ ((1-x)⁻¹ * (1-x)⁻¹)^2 := by gcongr
      _ = _ := by ring
  all_goals exact le_of_eq (by ring)

theorem local_compare (hd : finrank K M = 2) (hu : differentIdeal (𝓞 K) (𝓞 M) = ⊤)
    {χ ψ : SignChar (Cl K)} (hχ : ∀ y, χ (normCl K M y) = 1)
    (hψ : ∀ y, ψ (normCl K M y) = 1) {s : ℝ} (hs : 1 < s) (P : Pr K) :
    (overFactor M s P)^2 ≤ ep (wt s) P * ep (term χ s) P * ep (term ψ s) P *
      ep (term (χ*ψ) s) P := by
  have hp := over_count hd hu P
  rw [over_value]
  unfold ep
  rw [term_eval,term_eval,term_eval,coeff_mul]
  rcases (Nat.dvd_prime Nat.prime_two).mp (dvd_of_mul_right_eq _ hp) with hc|hc
  · rw [hc,one_mul] at hp
    rw [hc,hp,pow_one]
    exact inert_compare (wt_pos _ _) (wt_lt hs P) (coeff_sign _ _) (coeff_sign _ _)
  rw [hc] at hp
  have hf : inertia M P = 1 := by omega
  rw [hc,hf,pow_one,split_code P hf hχ,split_code P hf hψ,one_mul,one_mul,one_mul]
  exact le_of_eq (by ring)

end Density.Norms
