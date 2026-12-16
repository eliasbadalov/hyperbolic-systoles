import Density.ClosedRoots
import EveryGenus37.TraceSlots

open NumberField Module Finset
open scoped NumberField
noncomputable section
namespace EveryGenus37
variable {K : Type} [Field K] {ι : Type} [Fintype ι]

def conditioning (D : ι → Ideal (𝓞 K)) :=
  Ideal.span {(6:𝓞 K)} * ∏ i, D i

theorem conditioning_cost [NumberField K] {D : ι → Ideal (𝓞 K)} {q : ℕ} (hq : q.Prime)
    (hu : q < 2^27) (hD : ∀ i, (D i).absNorm = q^2) :
    0 < (conditioning D).absNorm ∧
    ((conditioning D).absNorm : ℝ) ≤ ((2:ℝ)^54)^Fintype.card ι * 6^finrank ℚ K := by
  have h6 : (Ideal.span {(6 : 𝓞 K)}).absNorm = 6^finrank ℚ K := by
    simpa only [RingOfIntegers.rank,Nat.cast_ofNat] using Ideal.absNorm_span_natCast (S := 𝓞 K) 6
  simp only [conditioning,map_mul,map_prod,h6,hD,prod_const,card_univ]
  have := hq.pos
  refine ⟨by positivity,?_⟩
  have h : q^2 ≤ 2^54 := by
    have h' := Nat.pow_le_pow_left hu.le 2
    rwa [← pow_mul] at h'
  rw [mul_comm]
  exact_mod_cast Nat.mul_le_mul_right (6^finrank ℚ K) (Nat.pow_le_pow_left h _)

theorem char_of_mem {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 K)) [P.IsMaximal]
    (hm : (p : 𝓞 K) ∈ P) : CharP (𝓞 K ⧸ P) p := by
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rwa [← map_natCast (Ideal.Quotient.mk P),Ideal.Quotient.eq_zero_iff_mem]

theorem conditioning_coprime {D : ι → Ideal (𝓞 K)} [∀ i, (D i).IsMaximal]
    {q p : ℕ} (hp : p.Prime) (hl : 6 < p) (hq : q.Prime) (hne : p ≠ q)
    (hD : ∀ i, (q : 𝓞 K) ∈ D i) (P : Ideal (𝓞 K)) [P.IsMaximal]
    (hm : (p : 𝓞 K) ∈ P) (m : ℕ) :
    IsCoprime (conditioning D) (P^m) := by
  apply IsCoprime.pow_right
  apply IsCoprime.mul_left
  · rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    have he := (inferInstance : P.IsMaximal).eq_of_le h le_sup_right
    have hn := Density.Tower.away_nat hp P hm (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 6) hl)
    rw [Nat.cast_ofNat] at hn
    apply hn
    rw [he]
    exact (Ideal.span_singleton_le_iff_mem _).mp le_sup_left
  · apply IsCoprime.prod_left
    intro i _
    apply Ideal.isCoprime_of_isMaximal
    intro he
    have ha := hD i
    rw [he] at ha
    exact Density.Tower.away_nat hp P hm (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp hne) ha

theorem conditioned_detector [NumberField K] {D : ι → Ideal (𝓞 K)} {A : Type} [CommRing A]
    (δ : ι → 𝓞 K →+* A) (hδ : ∀ i, RingHom.ker (δ i) = D i)
    {M : 𝓞 K} (hm : M-1 ∈ conditioning D) (i : ι) : δ i M = 1 := by
  have hd : conditioning D ≤ D i := Ideal.dvd_iff_le.mp
    (dvd_mul_of_dvd_right (dvd_prod_of_mem D (mem_univ i)) _)
  rw [← sub_eq_zero,← map_one (δ i),← map_sub,← RingHom.mem_ker,hδ]
  exact hd hm

theorem conditioned_odd {D : ι → Ideal (𝓞 K)} {M : 𝓞 K} (hm : M-1 ∈ conditioning D) :
    IsCoprime M 2 := by
  have h : conditioning D ≤ Ideal.span {(6:𝓞 K)} := Ideal.mul_le_left
  obtain ⟨k,hk⟩ := Ideal.mem_span_singleton.mp (h hm)
  exact ⟨1,-3*k,by rw [sub_eq_iff_eq_add.mp hk]; ring⟩

end EveryGenus37
