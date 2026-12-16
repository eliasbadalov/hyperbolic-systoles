import Density.Euler

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]
open IsDedekindDomain

theorem sieve_eval {f : Id K →* ℝ} (hf : Summable f) (T : Finset (Pr K)) :
    ∑' I, sieve f T I = (∑' I, f I) * ∏ P ∈ T, (1 - f (pid P)) := by
  induction T using Finset.induction_on with
  | empty => simp [sieve]
  | @insert P T hp ih =>
    rw [sieve_sum_step hf hp,ih,prod_insert hp]
    ac_rfl

theorem sieve_limit {f : Id K →* ℝ} (hf : Summable f) :
    Tendsto (fun T : Finset (Pr K) => ∑' I, sieve f T I) atTop (𝓝 1) := by
  let g := fun I : Id K => if I = 1 then (1:ℝ) else 0
  have he : ∑' I, g I = 1 := by simp [g]
  rw [← he]
  apply tendsto_tsum_of_dominated_convergence hf.norm _ (Eventually.of_forall (sieve_le f))
  intro I
  apply tendsto_const_nhds.congr'
  by_cases hi : I = 1
  · subst I
    have h (P : Pr K) : ¬ P.asIdeal ∣ (1 : Id K).val := P.prime.not_dvd_one
    exact Eventually.of_forall fun T => by
      change g 1 = sieve f T 1
      have hh : ∀ P ∈ T, ¬ P.asIdeal ∣ (1 : Id K).val := fun P _ => h P
      unfold sieve
      rw [ite_eq_left hh,map_one]
      simp [g]
  have ht : I.val ≠ ⊤ := fun he => hi (Subtype.ext (he.trans Ideal.one_eq_top.symm))
  obtain ⟨J,hj,hij⟩ := Ideal.exists_le_maximal I.val ht
  let P : Pr K := ⟨J,hj.isPrime,Ideal.IsMaximal.ne_bot_of_isIntegral_int J⟩
  filter_upwards [eventually_ge_atTop ({P} : Finset (Pr K))] with T hT
  have h : ¬ (∀ Q ∈ T, ¬ Q.asIdeal ∣ I.val) :=
    fun hh => hh P (hT (mem_singleton_self P)) (Ideal.dvd_iff_le.mpr hij)
  simp [sieve,h,g,hi]

def ep (f : Id K →* ℝ) (P : Pr K) := (1 - f (pid P))⁻¹

theorem euler_prod {f : Id K →* ℝ} (hf : Summable f) :
    HasProd (ep f) (∑' I, f I) := by
  have ht := sieve_limit hf
  have hl := tendsto_const_nhds (x := ∑' I, f I) |>.div ht one_ne_zero
  rw [div_one] at hl
  apply hl.congr'
  filter_upwards [ht.eventually_ne one_ne_zero] with T hT
  rw [Pi.div_apply]
  rw [sieve_eval hf] at hT ⊢
  have hn := left_ne_zero_of_mul hT
  unfold ep
  rw [prod_inv_distrib,← one_div,div_mul_eq_div_div,div_self hn]

end Density.Norms
