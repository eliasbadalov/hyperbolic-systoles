import Density.RootWeight
import Density.QDivisors

open Finset Module NumberField
open scoped NumberField Classical
noncomputable section
namespace Density.Average
open Ideals

variable {E : Type} [Field E] [NumberField E] {D B : Ideal (𝓞 E)}

theorem multiple_sum (s : Finset (Ideal (𝓞 E))) (hs : ∀ I ∈ s, I ≠ ⊥)
    (hd : D ≠ ⊥) (h : ∀ I ∈ s, I ≤ D) :
    ∑ I ∈ s, (D.absNorm:ℝ) * term I.absNorm ≤ 26^finrank ℚ E := by
  choose! t ht using fun I hI => Ideal.dvd_iff_le.mpr (h I hI)
  have hi : Set.InjOn t (s : Set (Ideal (𝓞 E))) := by
    intro I hI J hJ he
    rw [ht I hI,ht J hJ,he]
  have hh (J : Ideal (𝓞 E)) (hJ : J ∈ s.image t) : J ≠ ⊥ := by
    obtain ⟨I,hI,rfl⟩ := mem_image.mp hJ
    intro he
    exact hs I hI (by rw [ht I hI,he,Ideal.mul_bot])
  have hz := thin_zeta _ hh
  rw [sum_image hi] at hz
  refine le_trans (sum_le_sum ?_) hz
  intro I hI
  conv_lhs => rw [ht I hI,map_mul,term_mul,← mul_assoc]
  refine mul_le_of_le_one_left (term_nonneg _) ?_
  have hp : 1 ≤ (D.absNorm:ℝ) := by exact_mod_cast pos hd
  have hr : 1 ≤ root D.absNorm := root_one.symm.trans_le (root_mono zero_le_one hp)
  unfold term
  rw [← mul_div_assoc,mul_one]
  have : (0:ℝ) < D.absNorm := by linarith
  exact (div_le_one (mul_pos this (by linarith))).mpr (le_mul_of_one_le_right this.le hr)

def tau (B : Ideal (𝓞 E)) : ℝ := (divisors B).card

theorem tau_pos (hb : B ≠ ⊥) : 0 < tau B := by
  unfold tau
  exact_mod_cast card_pos.mpr ⟨B,(mem_divisors hb).mpr le_rfl⟩

theorem gcd_sum (hb : B ≠ ⊥) (s : Finset (Ideal (𝓞 E))) (hs : ∀ I ∈ s, I ≠ ⊥) :
    ∑ I ∈ s, ((I ⊔ B).absNorm:ℝ) * term I.absNorm ≤ tau B * 26^finrank ℚ E := by
  have hf (I : Ideal (𝓞 E)) (_ : I ∈ s) : I ⊔ B ∈ divisors B :=
    (mem_divisors hb).mpr le_sup_right
  rw [← sum_fiberwise_of_maps_to hf,tau,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun D hD => ?_
  have hd := ne_bot hb ((mem_divisors hb).mp hD)
  refine le_trans (sum_le_sum ?_) (multiple_sum _ (fun I h => hs I (mem_filter.mp h).1) hd
    (fun I h => le_sup_left.trans_eq (mem_filter.mp h).2))
  intro I h
  rw [(mem_filter.mp h).2]

def damp (B I : Ideal (𝓞 E)) : ℝ :=
  term I.absNorm + ((I ⊔ B).absNorm:ℝ) * term I.absNorm / tau B

theorem damp_nonneg (B I : Ideal (𝓞 E)) : 0 ≤ damp B I := by
  unfold damp tau term root
  positivity

theorem damp_sum (hb : B ≠ ⊥) (s : Finset (Ideal (𝓞 E))) (hs : ∀ I ∈ s, I ≠ ⊥) :
    ∑ I ∈ s, damp B I ≤ 2 * 26^finrank ℚ E := by
  unfold damp
  rw [sum_add_distrib,← sum_div,two_mul]
  exact add_le_add (thin_zeta s hs)
    ((div_le_iff₀ (tau_pos hb)).mpr ((gcd_sum hb s hs).trans_eq (mul_comm _ _)))

end Density.Average
