import Mathlib.NumberTheory.NumberField.DedekindZeta

open Finset Module NumberField
open scoped NumberField
namespace Density.Zeta

variable {E : Type} [Field E] [NumberField E]

lemma norm_prime {P : Ideal (𝓞 E)} (hP : P.IsMaximal) :
    (P.absNorm.minFac).Prime ∧ P.absNorm.minFac ∣ P.absNorm ∧
    (↑P.absNorm.minFac : 𝓞 E) ∈ P ∧
    ∀ q : ℕ, q.Prime → q ∣ P.absNorm → q = P.absNorm.minFac := by
  obtain ⟨p,n,hn,hpP,hp,h⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hn1 : P.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp hP.ne_top
  have hf := Nat.minFac_prime hn1
  have hd := Nat.minFac_dvd P.absNorm
  have hq : ∀ q : ℕ, q.Prime → q ∣ P.absNorm → q = p := by
    intro q hq hdiv
    rw [h] at hdiv
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdiv)
  have he := hq _ hf hd
  exact ⟨hf,hd,by rw [he]; exact hpP,fun q hq' hdiv => (hq q hq' hdiv).trans he.symm⟩

def fiber (E : Type) [Field E] [NumberField E] (p : ℕ) : Set (Ideal (𝓞 E)) :=
  {P | P.IsMaximal ∧ P.absNorm.minFac = p}

lemma norm_dvd {p : ℕ} {P : Ideal (𝓞 E)} (hP : P ∈ fiber E p) :
    Ideal.span {(p : 𝓞 E)} ≤ P ∧ p ∣ P.absNorm := by
  rcases hP with ⟨hm,rfl⟩
  obtain ⟨_,hd,hmem,_⟩ := norm_prime hm
  exact ⟨(Ideal.span_singleton_le_iff_mem _).mpr hmem,hd⟩

/-- The primes over p fit in at most [E:ℚ] slots. This argument uses
coprimality of distinct maximal ideals and the norm of (p). -/
theorem prime_slots (E : Type) [Field E] [NumberField E] {p : ℕ} (hp : p.Prime) :
    Nonempty (fiber E p ↪ Fin (finrank ℚ E)) := by
  classical
  have hf : (fiber E p).Finite := by
    apply (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 E) (p^finrank ℚ E)).subset
    intro P hP
    have hd := Ideal.absNorm_dvd_absNorm_of_le (norm_dvd hP).1
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hd
    exact Nat.le_of_dvd (pow_pos hp.pos _) hd
  let _ := hf.fintype
  have hle : Ideal.span {(p : 𝓞 E)} ≤ ∏ P : fiber E p, P.val := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · exact le_iInf₂ fun P _ => (norm_dvd P.prop).1
    intro P _ Q _ hne
    have hP : P.val.IsMaximal := P.prop.1
    have hQ : Q.val.IsMaximal := Q.prop.1
    exact Ideal.isCoprime_of_isMaximal fun h => hne (Subtype.ext h)
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, map_prod] at hd
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, ← Nat.pow_le_pow_iff_right hp.one_lt]
  apply le_trans _ (Nat.le_of_dvd (pow_pos hp.pos _) hd)
  rw [← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun P _ => ?_
  have h0 : P.val.absNorm ≠ 0 := by
    intro he
    have hm := P.prop.1
    exact Ideal.IsMaximal.ne_bot_of_isIntegral_int P.val (Ideal.absNorm_eq_zero_iff.mp he)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (norm_dvd P.prop).2

open Classical in
noncomputable def slot (P : Ideal (𝓞 E)) : Fin (finrank ℚ E) :=
  if h : P.IsMaximal then
    (prime_slots E (norm_prime h).1).some ⟨P,h,rfl⟩
  else ⟨0, finrank_pos⟩

theorem slot_injective {P Q : Ideal (𝓞 E)} (hP : P.IsMaximal) (hQ : Q.IsMaximal)
    (he : slot P = slot Q) (hp : P.absNorm.minFac ∣ Q.absNorm) : P = Q := by
  have heq := (norm_prime hQ).2.2.2 _ (norm_prime hP).1 hp
  let p := P.absNorm.minFac
  let f := (prime_slots E (norm_prime hP).1).some
  suffices h : f ⟨P,hP,rfl⟩ = f ⟨Q,hQ,heq.symm⟩ from congrArg Subtype.val (f.injective h)
  have aux (A : Ideal (𝓞 E)) (hA : A.IsMaximal) (q : ℕ) (hq : q.Prime)
      (ha : A.absNorm.minFac = q) : (prime_slots E hq).some ⟨A,hA,ha⟩ = slot A := by
    subst q
    simp only [slot, dite_eq_left hA]
  exact ((aux P hP p (norm_prime hP).1 rfl).trans he).trans
    (aux Q hQ p (norm_prime hP).1 heq.symm).symm

end Density.Zeta
