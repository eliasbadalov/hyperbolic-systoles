import Density.LocalClasses

open NumberField Module
open scoped NumberField Pointwise
namespace Density.Tower

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

omit [NumberField L] in
theorem over_two (P : Ideal (𝓞 L)) [hP : P.IsMaximal] (h : (2:𝓞 L) ∈ P) :
    P.LiesOver (Ideal.span ({(2:ℤ)} : Set ℤ)) := by
  apply (Ideal.liesOver_span_iff hP.ne_top (by norm_num; decide : Prime (2:ℤ))).mpr
  simpa using h

theorem two_index (hk : finrank ℚ k = 2) (hd : Dyadic k L)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] (h : (2:𝓞 L) ∈ Q) :
    Q.ramificationIdx ℤ ≤ 2 ∧ Q.absNorm ≤ 4 := by
  let P := Q.under (𝓞 k)
  let I := Ideal.span ({(2:ℤ)} : Set ℤ)
  have hI : I.IsPrime := (Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr (by norm_num; decide)
  have hmax : I.IsMaximal := hI.isMaximal (mt Ideal.span_singleton_eq_bot.mp (by decide : (2:ℤ) ≠ 0))
  have hP : P.IsMaximal := inferInstance
  have hp : (2:𝓞 k) ∈ P := by rw [Ideal.mem_of_liesOver Q P,map_ofNat]; exact h
  have hl : P.LiesOver I := over_two P hp
  obtain ⟨he,hf⟩ := hd Q inferInstance h
  rw [Ideal.ramificationIdx_tower (R := ℤ) P Q,he,mul_one,← Ideal.absNorm_pow_inertiaDeg P Q,hf,pow_one]
  constructor
  · let q : I.primesOver (𝓞 k) := Ideal.primesOver.mk I P
    have hu := Finset.single_le_sum (s := Finset.univ)
      (f := fun p : I.primesOver (𝓞 k) => p.val.ramificationIdx ℤ * p.val.inertiaDeg ℤ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    rw [Ideal.sum_ramification_inertia_eq_finrank,RingOfIntegers.rank,hk] at hu
    exact (Nat.le_mul_of_pos_right _ (P.inertiaDeg_pos ℤ)).trans hu
  · have hl' : Ideal.span {((2:ℕ):𝓞 k)} ≤ P :=
      (Ideal.span_singleton_le_iff_mem _).mpr (by simpa using hp)
    have hu := Ideal.absNorm_dvd_absNorm_of_le hl'
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,hk] at hu
    exact Nat.le_of_dvd (by decide) hu

theorem clear_two (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] (hm : (2:𝓞 L) ∈ Q)
    (he : Q.ramificationIdx ℤ ≤ 2) (t : 𝓞 L) (ht : t ∈ Q^6) :
    ∃ z : 𝓞 L, z ∉ Q ∧ (8:𝓞 L) ∣ z^2 * t := by
  let I := Ideal.span ({(2:ℤ)} : Set ℤ)
  let D := Ideal.span ({(2:𝓞 L)} : Set (𝓞 L))
  have hl : Q.LiesOver I := over_two Q hm
  have hI : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (by decide : (2:ℤ) ≠ 0)
  have hD : D ≠ 0 := mt Ideal.span_singleton_eq_bot.mp two_ne_zero
  have hmap : I.map (algebraMap ℤ (𝓞 L)) = D := by
    unfold I D
    rw [Ideal.map_span,Set.image_singleton,map_ofNat]
  have hq : Q ≠ 0 := Ideal.IsMaximal.ne_bot_of_isIntegral_int Q
  obtain ⟨n,B,hn,hb⟩ := WfDvdMonoid.max_power_factor' hD
    (show ¬ IsUnit Q from fun h => hQ.ne_top (Ideal.isUnit_iff.mp h))
  have hr : I.ramificationIdx' Q = n := by
    apply Ideal.ramificationIdx'_spec
    · rw [hmap,hb]; exact Ideal.mul_le_left
    rw [hmap,hb,pow_succ,← Ideal.dvd_iff_le,mul_dvd_mul_iff_left (pow_ne_zero _ hq)]
    exact hn
  rw [Ideal.ramificationIdx'_eq_ramificationIdx I Q hI] at hr
  rw [hr] at he
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp (show ¬ (B : Set (𝓞 L)) ⊆ Q from
    fun h => hn (Ideal.dvd_iff_le.mpr h))
  refine ⟨z^3,fun h => hz' (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h),?_⟩
  rw [← Ideal.mem_span_singleton,show (8:𝓞 L) = 2^3 by norm_num,← Ideal.span_singleton_pow,
    show Ideal.span {(2:𝓞 L)} = D from rfl,hb,mul_pow,← pow_mul,pow_two,mul_comm _ t]
  exact Ideal.mul_mem_mul (Ideal.pow_le_pow_right (by omega : n*3 ≤ 6) ht)
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hz 3))

end Density.Tower
