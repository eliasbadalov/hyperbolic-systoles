import Density.CostMean

open NumberField Module Finset
open scoped NumberField Classical
noncomputable section
namespace Density.Average
open Ideals

theorem interpolate {m D H X N : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ D) (_hh : 0 ≤ H)
    (hn : 0 ≤ N) (he : H^5 = D^4) (h : m*D ≤ X) (h' : m*N ≤ X) :
    m * H * (root N)^5 ≤ X := by
  have hx : 0 ≤ X := (mul_nonneg hm hd).trans h
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) hx
  rw [mul_pow,mul_pow,he,← pow_mul,show 5*5 = (25:ℕ) by decide,root_pow hn]
  calc
    _ = (m*D)^4 * (m*N) := by ring
    _ ≤ X^4 * X := mul_le_mul (pow_le_pow_left₀ (by positivity) h _) h'
      (by positivity) (by positivity)
    _ = _ := by ring

variable {E : Type} [Field E] [NumberField E] {B : Ideal (𝓞 E)}
    {ι : Type} [Fintype ι] {D H X : ℝ}

theorem over_ideals (hb : B ≠ ⊥) (A : ι → Ideal (𝓞 E)) (ha : ∀ i, A i ≠ ⊥)
    (hd : 0 ≤ D) (hh : 0 ≤ H) (he : H^5 = D^4)
    (h : Fintype.card ι * D ≤ X)
    (h' : ∀ I : Ideal (𝓞 E), I ≠ ⊥ →
      ((univ.filter (fun i => A i ≤ I)).card:ℝ) * I.absNorm ≤ X) :
    H * (∑ i, ∑ I ∈ divisors (A i), damp B I * (root I.absNorm)^5) ≤
      X * limit (finrank ℚ E) := by
  let s := univ.biUnion fun i => divisors (A i)
  have hs (I : Ideal (𝓞 E)) (hI : I ∈ s) : I ≠ ⊥ := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hI
    exact ne_bot (ha i) ((mem_divisors (ha i)).mp hi)
  let w (I : Ideal (𝓞 E)) := damp B I * (root I.absNorm)^5
  have hsum (i : ι) : ∑ I ∈ divisors (A i), w I =
      ∑ I ∈ s, if A i ≤ I then w I else 0 := by
    rw [← sum_filter]
    have ht : s.filter (fun I => A i ≤ I) = divisors (A i) := by
      ext I
      rw [mem_filter,mem_divisors (ha i)]
      exact and_iff_right_of_imp fun hi =>
        mem_biUnion.mpr ⟨i,mem_univ _,(mem_divisors (ha i)).mpr hi⟩
    rw [ht]
  have hx := (mul_nonneg (Nat.cast_nonneg _) hd).trans h
  change H * (∑ i, ∑ I ∈ divisors (A i), w I) ≤ _
  simp_rw [hsum]
  rw [sum_comm,mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (damp_sum hb s hs) hx)
  rw [mul_sum]
  refine sum_le_sum fun I hI => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  let t := univ.filter (fun i => A i ≤ I)
  have hm : (t.card:ℝ) * D ≤ X :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ t)) hd).trans h
  have hi := interpolate (by positivity) hd hh (by positivity) he hm (h' I (hs I hI))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (damp_nonneg B I))
  unfold w t
  exact le_of_eq (by ring)

theorem mean_bound (b : 𝓞 E) (hb : Ideal.span {2*b} ≠ ⊥)
    (A : ι → Ideal (𝓞 E)) (ha : ∀ i, A i ≠ ⊥)
    (hd : 0 ≤ D) (hh : 0 ≤ H) (he : H^5 = D^4)
    (h : Fintype.card ι * D ≤ X)
    (h' : ∀ I : Ideal (𝓞 E), I ≠ ⊥ →
      ((univ.filter (fun i => A i ≤ I)).card:ℝ) * I.absNorm ≤ X) :
    H * (∑ i, Quat.cost b (A i)) ≤
      tau (Ideal.span {2*b}) * limit (finrank ℚ E)^5 * X := by
  have hv := sum_le_sum (s := univ) fun i _ => cost_mean (ha i) b hb
  rw [← mul_sum] at hv
  refine (mul_le_mul_of_nonneg_left hv hh).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (over_ideals hb A ha hd hh he h h')
    (mul_nonneg (tau_pos hb).le (by positivity))).trans_eq ?_
  ring

end Density.Average
