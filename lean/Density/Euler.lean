import Density.LWeight

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]
open IsDedekindDomain

abbrev Pr (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
def pid (P : Pr K) : Id K := ⟨P.asIdeal,mem_nonZeroDivisors_iff_ne_zero.mpr P.ne_bot⟩

def sieve (f : Id K →* ℝ) (T : Finset (Pr K)) (I : Id K) : ℝ :=
  if ∀ P ∈ T, ¬ P.asIdeal ∣ I.val then f I else 0

theorem sieve_le (f : Id K →* ℝ) (T : Finset (Pr K)) (I : Id K) :
    ‖sieve f T I‖ ≤ ‖f I‖ := by
  unfold sieve
  split <;> simp

theorem sieve_step (f : Id K →* ℝ) {P : Pr K} {T : Finset (Pr K)} (hp : P ∉ T) (I : Id K) :
    sieve f T (pid P * I) - sieve f (insert P T) (pid P * I) = f (pid P) * sieve f T I := by
  have h : (∀ Q ∈ T, ¬ Q.asIdeal ∣ (pid P * I).val) ↔ ∀ Q ∈ T, ¬ Q.asIdeal ∣ I.val := by
    constructor
    · exact fun he Q hQ h => he Q hQ (dvd_mul_of_dvd_right h _)
    intro he Q hQ h
    rcases Q.prime.dvd_or_dvd h with h'|h'
    · have heq : Q.asIdeal = P.asIdeal :=
        associated_iff_eq.mp (Q.irreducible.associated_of_dvd P.irreducible h')
      exact hp (HeightOneSpectrum.ext heq ▸ hQ)
    exact he Q hQ h'
  have hx : ¬ (∀ Q ∈ insert P T, ¬ Q.asIdeal ∣ (pid P * I).val) :=
    fun he => he P (mem_insert_self _ _) (dvd_mul_right _ _)
  unfold sieve
  simp only [ite_eq_right hx,sub_zero,h,map_mul,mul_ite,mul_zero]

theorem sieve_sum_step {f : Id K →* ℝ} (hf : Summable f)
    {P : Pr K} {T : Finset (Pr K)} (hp : P ∉ T) :
    ∑' I, sieve f (insert P T) I = (∑' I, sieve f T I) * (1 - f (pid P)) := by
  have h (S : Finset (Pr K)) : Summable (sieve f S) := hf.norm.of_norm_bounded (sieve_le f S)
  let a := fun I : Id K => sieve f T I - sieve f (insert P T) I
  have hi : Function.Injective (fun I : Id K => pid P * I) := fun _ _ he =>
    Subtype.ext (mul_left_cancel₀ (id_ne (pid P)) (congrArg Subtype.val he))
  have ha : Function.support a ⊆ Set.range (fun I : Id K => pid P * I) := by
    intro I hI
    by_cases hd : P.asIdeal ∣ I.val
    · obtain ⟨J,hj⟩ := hd
      have hn : J ≠ 0 := fun hz => id_ne I (by rw [hj,hz,mul_zero])
      exact ⟨⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩,Subtype.ext hj.symm⟩
    apply (hI ?_).elim
    simp [a,sieve,hd]
  have he := hi.tsum_eq ha
  change (∑' I, (sieve f T (pid P * I) - sieve f (insert P T) (pid P * I))) =
    ∑' I, (sieve f T I - sieve f (insert P T) I) at he
  simp_rw [sieve_step f hp] at he
  rw [tsum_mul_left,(h T).tsum_sub (h _)] at he
  linarith

end Density.Norms
