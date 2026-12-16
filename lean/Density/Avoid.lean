import Density.Labels

open NumberField Finset
open scoped NumberField
namespace Density.Tower

/-- Simultaneously attain the minimum order of an ideal at a finite set
of primes. The coefficients are the usual CRT idempotents. -/
theorem choose_minimal {R : Type} [CommRing R] [IsDedekindDomain R]
    (J : Ideal R) (hJ : J ≠ 0) (T : Set (Ideal R)) (ht : T.Finite)
    (hp : ∀ P ∈ T, P.IsMaximal) :
    ∃ b : R, b ≠ 0 ∧ b ∈ J ∧ ∀ P ∈ T, b ∉ J*P := by
  classical
  let _ := ht.fintype
  by_cases h : Nonempty T
  case neg =>
    obtain ⟨b,hb,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    exact ⟨b,hne,hb,fun P hP => (h ⟨⟨P,hP⟩⟩).elim⟩
  have pick (P : T) : ∃ x : R, x ∈ J ∧ x ∉ J*P.val := by
    apply Set.not_subset.mp
    intro hl
    have he : J = J*P.val := le_antisymm hl Ideal.mul_le_left
    have hone : P.val = 1 := mul_left_cancel₀ hJ (he.symm.trans (mul_one _).symm)
    exact (hp P.val P.prop).ne_top (hone.trans Ideal.one_eq_top)
  choose x hx hne using pick
  have pair : Pairwise fun i j : T => IsCoprime i.val j.val := by
    intro i j hij
    have hi := hp _ i.prop
    have hj := hp _ j.prop
    exact Ideal.isCoprime_of_isMaximal (fun he => hij (Subtype.ext he))
  have crt (i : T) : ∃ e : R, e-1 ∈ i.val ∧ ∀ j : T, j ≠ i → e ∈ j.val := by
    obtain ⟨u,hu⟩ := Ideal.quotientInfToPiQuotient_surj (I := fun j : T => j.val) pair
      (fun j => if j = i then 1 else 0)
    obtain ⟨e,rfl⟩ := Ideal.Quotient.mk_surjective u
    refine ⟨e,Ideal.Quotient.eq.mp ?_,fun j hj => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    · simpa [Ideal.quotientInfToPiQuotient_mk] using congrFun hu i
    · simpa [Ideal.quotientInfToPiQuotient_mk,hj] using congrFun hu j
  choose e he he' using crt
  let b := ∑ i, x i * e i
  have ha (i : T) : b ∉ J*i.val := by
    intro hbi
    have hr : ∑ j ∈ univ.erase i, x j * e j ∈ J*i.val :=
      Ideal.sum_mem _ fun j hj => Ideal.mul_mem_mul (hx j) (he' j i (mem_erase.mp hj).1.symm)
    have hd := (J*i.val).sub_mem hbi hr
    unfold b at hd
    rw [← sum_erase_add _ _ (mem_univ i),add_sub_cancel_left] at hd
    have hu := (J*i.val).sub_mem hd (Ideal.mul_mem_mul (hx i) (he i))
    rw [mul_sub,mul_one,sub_sub_cancel] at hu
    exact hne i hu
  refine ⟨b,fun h0 => ha h.some (h0 ▸ (J*h.some.val).zero_mem),
    Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (hx i)),fun P hP => ha ⟨P,hP⟩⟩

theorem remove_marked {L : Type} [Field L] [NumberField L] {a : 𝓞 L} (ha : a ≠ 0)
    (hs : IsSquare (Ideal.span {a})) (T : Set (Ideal (𝓞 L))) (ht : T.Finite)
    (hp : ∀ Q ∈ T, Q.IsMaximal) :
    ∃ b z : 𝓞 L, b ≠ 0 ∧ z ≠ 0 ∧ b^2 = a*z ∧ IsSquare (Ideal.span {z}) ∧
      ∀ Q ∈ T, z ∉ Q := by
  obtain ⟨J,hJ⟩ := hs
  have hn : Ideal.span {a} ≠ 0 := mt Ideal.span_singleton_eq_bot.mp ha
  have hj : J ≠ 0 := by intro h; apply hn; rw [hJ,h,zero_mul]
  obtain ⟨b,hb,hbj,hbt⟩ := choose_minimal J hj T ht hp
  have hd : a ∣ b^2 := by
    rw [← Ideal.mem_span_singleton,hJ,pow_two]
    exact Ideal.mul_mem_mul hbj hbj
  obtain ⟨z,hz⟩ := hd
  have hzn : z ≠ 0 := fun h => pow_ne_zero 2 hb (hz.trans (by rw [h,mul_zero]))
  obtain ⟨K,hK⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hbj)
  have he : Ideal.span {z} = K*K := by
    apply mul_left_cancel₀ hn
    rw [Ideal.span_singleton_mul_span_singleton,← hz,← Ideal.span_singleton_pow,
      hK,mul_pow,pow_two,pow_two,hJ]
  refine ⟨b,z,hb,hzn,hz,⟨K,he⟩,?_⟩
  intro Q hQ hm
  have hle := (Ideal.span_singleton_le_iff_mem Q).mpr hm
  rw [he] at hle
  have hsub : K ≤ Q := ((Ideal.IsPrime.mul_le (hp Q hQ).isPrime).mp hle).elim id id
  apply hbt Q hQ
  rw [← Ideal.span_singleton_le_iff_mem,hK]
  exact mul_le_mul_right hsub J

theorem avoid_all {L : Type} [Field L] [NumberField L] {a : 𝓞 L} (ha : a ≠ 0)
    (hs : IsSquare (Ideal.span {a})) {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) :
    ∃ b z : 𝓞 L, b ≠ 0 ∧ z ≠ 0 ∧ b^2 = a*z ∧ IsSquare (Ideal.span {z}) ∧ Avoids S z := by
  let V := fun p : ℕ => {P : Ideal (𝓞 L) | P.IsMaximal ∧ (p:𝓞 L) ∈ P}
  let T := ⋃ p ∈ (insert 2 S : Finset ℕ), V p
  have hf : T.Finite := by
    refine (insert 2 S : Finset ℕ).finite_toSet.biUnion ?_
    intro p h
    have hpr : p.Prime := (mem_insert.mp h).elim (fun he => he.symm ▸ Nat.prime_two) (hp p)
    apply (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 L) (p^Module.finrank ℚ L)).subset
    intro P hP
    have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hP.2)
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank] at hd
    exact Nat.le_of_dvd (pow_pos hpr.pos _) hd
  have ht (P) (hP : P ∈ T) : P.IsMaximal := by
    obtain ⟨p,hp'⟩ := Set.mem_iUnion.mp hP
    obtain ⟨_,hv⟩ := Set.mem_iUnion.mp hp'
    exact hv.1
  obtain ⟨b,z,hb,hz,he,hi,hv⟩ := remove_marked ha hs T hf ht
  exact ⟨b,z,hb,hz,he,hi,fun p h P hP hm =>
    hv P (Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨h,hP,hm⟩⟩)⟩

end Density.Tower
