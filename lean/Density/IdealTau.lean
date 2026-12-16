import Density.WeightedZeta
import Density.NatTau

open NumberField Module Finset UniqueFactorizationMonoid
open scoped NumberField Classical
noncomputable section
namespace Density.Average
open Ideals

variable {E : Type} [Field E] [NumberField E] {B : Ideal (𝓞 E)}

set_option exponentiation.threshold 11000 in
theorem ideal_divisor_bound (hb : B ≠ ⊥) :
    (divisors B).card ^ 8 ≤ (2:ℕ)^(10240*finrank ℚ E) * B.absNorm := by
  let code (I : Ideal (𝓞 E)) := Zeta.coords (normalizedFactors I)
  have hp : ∏ i, code B i = B.absNorm := by
    rw [Zeta.coords_prod,Ideal.prod_normalizedFactors_eq_self hb]
  have hi (i : Fin (finrank ℚ E)) : code B i ≠ 0 := by
    intro he
    have hn := pos hb
    rw [← hp,prod_eq_zero (mem_univ i) he] at hn
    exact Nat.lt_irrefl _ hn
  let t := Fintype.piFinset (fun i => (code B i).divisors)
  have hI (I : Ideal (𝓞 E)) (h : I ∈ divisors B) := ne_bot hb ((mem_divisors hb).mp h)
  have hinj : Set.InjOn code (divisors B : Set (Ideal (𝓞 E))) := by
    intro I h J h' he
    have hw := congrArg Multiset.prod (Zeta.coords_inj (Zeta.max_factors I)
      (Zeta.max_factors J) he)
    rwa [Ideal.prod_normalizedFactors_eq_self (hI I h),
      Ideal.prod_normalizedFactors_eq_self (hI J h')] at hw
  have hs : (divisors B).image code ⊆ t := by
    intro x hx
    obtain ⟨I,h,rfl⟩ := mem_image.mp hx
    obtain ⟨J,hj⟩ := Ideal.dvd_iff_le.mpr ((mem_divisors hb).mp h)
    have hj' : J ≠ 0 := fun e => hb (by rw [hj,e,mul_zero]; rfl)
    refine Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨⟨code J i,?_⟩,hi i⟩
    conv_lhs => rw [hj]
    simp only [code,Zeta.coords,normalizedFactors_mul (hI I h) hj',Multiset.map_add,
      Multiset.prod_add]
  have hc := card_le_card hs
  rw [card_image_of_injOn hinj,Fintype.card_piFinset] at hc
  have hn := prod_le_prod₀ (s := univ)
    (fun i _ => Nat.zero_le ((code B i).divisors.card^8))
    (fun i _ => nat_divisor_bound (hi i))
  rw [prod_pow,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul,hp] at hn
  exact (Nat.pow_le_pow_left hc 8).trans hn

theorem tau_bound (hb : B ≠ ⊥) :
    tau B ^ 8 ≤ (2:ℝ)^(10240*finrank ℚ E) * B.absNorm := by
  unfold tau
  exact_mod_cast ideal_divisor_bound hb

end Density.Average
