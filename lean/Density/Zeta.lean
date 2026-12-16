import Density.PrimeSlots
import Density.ZetaSum

open Finset Module NumberField UniqueFactorizationMonoid
open scoped NumberField
namespace Density.Zeta

variable {E : Type} [Field E] [NumberField E]

noncomputable def coords (s : Multiset (Ideal (𝓞 E))) (i : Fin (finrank ℚ E)) : ℕ :=
  (s.map fun P => if i = slot P then P.absNorm else 1).prod

lemma coords_cons (P : Ideal (𝓞 E)) (s : Multiset (Ideal (𝓞 E))) (i : Fin (finrank ℚ E)) :
    coords (P ::ₘ s) i = (if i = slot P then P.absNorm else 1) * coords s i := by
  simp [coords]

lemma coords_prod (s : Multiset (Ideal (𝓞 E))) :
    ∏ i, coords s i = s.prod.absNorm := by
  induction s using Multiset.induction_on with
  | empty => simp [coords]
  | cons P s ih =>
    simp only [coords_cons, prod_mul_distrib, ih, Multiset.prod_cons, map_mul]
    simp

lemma recover {P : Ideal (𝓞 E)} (hP : P.IsMaximal) {s : Multiset (Ideal (𝓞 E))}
    (hs : ∀ Q ∈ s, Q.IsMaximal) (hd : P.absNorm.minFac ∣ coords s (slot P)) :
    P ∈ s := by
  have hp := (norm_prime hP).1
  induction s using Multiset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa [coords] using hd)).elim
  | cons Q s ih =>
    rw [coords_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · split at h
      next he => exact Multiset.mem_cons.mpr (.inl (slot_injective hP (hs Q (by simp)) he h))
      next => exact (hp.not_dvd_one h).elim
    · exact Multiset.mem_cons.mpr (.inr (ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq)) h))

lemma recover_cons {P : Ideal (𝓞 E)} {s t : Multiset (Ideal (𝓞 E))}
    (hs : ∀ Q ∈ P ::ₘ s, Q.IsMaximal) (ht : ∀ Q ∈ t, Q.IsMaximal)
    (he : coords (P ::ₘ s) = coords t) : P ∈ t := by
  have hP := hs P (by simp)
  apply recover hP ht
  rw [← he, coords_cons, ite_eq_left rfl]
  exact dvd_mul_of_dvd_left (norm_prime hP).2.1 _

theorem coords_inj {s t : Multiset (Ideal (𝓞 E))}
    (hs : ∀ Q ∈ s, Q.IsMaximal) (ht : ∀ Q ∈ t, Q.IsMaximal)
    (he : coords s = coords t) : s = t := by
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    induction t using Multiset.induction_on with
    | empty => rfl
    | cons P t _ => exact (Multiset.notMem_zero P (recover_cons ht hs he.symm)).elim
  | cons P s ih =>
    obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem (recover_cons hs ht he)
    congr 1
    apply ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))
      (fun Q hQ => ht Q (Multiset.mem_cons_of_mem hQ))
    funext i
    have hc := congrFun he i
    rw [coords_cons, coords_cons] at hc
    have hm := hs P (by simp)
    have hn : 0 < P.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
      (Ideal.IsMaximal.ne_bot_of_isIntegral_int P))
    exact Nat.eq_of_mul_eq_mul_left (by split <;> positivity) hc

lemma max_factors (I : Ideal (𝓞 E)) :
    ∀ P ∈ normalizedFactors I, P.IsMaximal := by
  intro P h
  have hp := prime_of_normalized_factor P h
  exact (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero

theorem zeta_bounds (E : Type) [Field E] [NumberField E] :
    1 ≤ (dedekindZeta E 2).re ∧ (dedekindZeta E 2).re ≤ 2^finrank ℚ E := by
  apply bounds E (fun I => coords (normalizedFactors I))
  · intro I hI J hJ he
    have h := congrArg Multiset.prod (coords_inj (max_factors I) (max_factors J) he)
    rwa [Ideal.prod_normalizedFactors_eq_self hI, Ideal.prod_normalizedFactors_eq_self hJ] at h
  intro I hI
  rw [coords_prod, Ideal.prod_normalizedFactors_eq_self hI]

end Density.Zeta
