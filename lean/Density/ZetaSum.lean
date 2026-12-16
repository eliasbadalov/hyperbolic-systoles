import Mathlib.NumberTheory.NumberField.DedekindZeta

open NumberField Finset Module
open scoped NumberField
namespace Density.Zeta

noncomputable def weight (n : ℕ) : ℝ := ((n : ℝ)^2)⁻¹

lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by unfold weight; positivity

lemma partial_sum (n : ℕ) : ∑ m ∈ range (n + 2), weight m ≤ 2 - ((n:ℝ)+1)⁻¹ := by
  induction n with
  | zero => norm_num [sum_range_succ, weight]
  | succ n ih =>
    rw [sum_range_succ]
    apply (add_le_add_left ih _).trans
    unfold weight
    push_cast
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hn' : 0 < (n:ℝ)+1+1 := by positivity
    rw [show (n:ℝ)+2 = n+1+1 by ring]
    field_simp
    nlinarith

/-- A norm-preserving injection on nonzero objects is enough for the
upper bound. No asymptotic estimate or Euler product is required. -/
theorem partial_bound {α : Type*} {d : ℕ} (N : α → ℕ) (code : α → Fin d → ℕ)
    (hinj : Set.InjOn code {x | N x ≠ 0})
    (hprod : ∀ x, N x ≠ 0 → ∏ i, code x i = N x)
    (s : Finset α) : ∑ x ∈ s, weight (N x) ≤ 2^d := by
  classical
  let t := s.filter fun x => N x ≠ 0
  let B := t.sup fun x => univ.sup (code x)
  have hc : Set.InjOn code (t : Set α) :=
    hinj.mono fun x hx => (mem_filter.mp hx).2
  have hs : t.image code ⊆ Fintype.piFinset (fun _ : Fin d => range (B+2)) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_
    have hi : code x i ≤ B := (le_sup (f := code x) (mem_univ i)).trans
      (le_sup (f := fun x => univ.sup (code x)) hx)
    exact lt_of_le_of_lt hi (by omega)
  calc
    _ = ∑ x ∈ t, weight (N x) := by
      unfold t
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : N x = 0 <;> simp [h, weight]
    _ = ∑ v ∈ t.image code, ∏ i, weight (v i) := by
      rw [sum_image hc]
      refine sum_congr rfl fun x hx => ?_
      rw [← hprod x (mem_filter.mp hx).2]
      simp only [weight, Nat.cast_prod, prod_pow, prod_inv_distrib]
    _ ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin d => range (B+2)), ∏ i, weight (v i) :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => prod_nonneg fun _ _ => weight_nonneg _
    _ = (∑ i ∈ range (B+2), weight i)^d := (sum_pow' _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => weight_nonneg _)
      ((partial_sum B).trans (sub_le_self _ (by positivity))) d

variable (E : Type) [Field E] [NumberField E]

theorem series (hs : Summable fun I : Ideal (𝓞 E) => weight I.absNorm) :
    (dedekindZeta E 2).re = ∑' I : Ideal (𝓞 E), weight I.absNorm := by
  have hh := (hs.hasSum.tsum_fiberwise (Ideal.absNorm (S := 𝓞 E))).tsum_eq
  have he : dedekindZeta E 2 = (↑(∑' I : Ideal (𝓞 E), weight I.absNorm) : ℂ) := by
    rw [← hh, Complex.ofReal_tsum, dedekindZeta, LSeries]
    refine tsum_congr fun n => ?_
    rw [LSeries.term_of_ne_zero' (by norm_num), Complex.cpow_ofNat]
    let F := {I : Ideal (𝓞 E) // I.absNorm = n}
    change _ = (↑(∑' I : F, weight I.val.absNorm) : ℂ)
    have h : (fun I : F => weight I.val.absNorm) = fun _ : F => weight n :=
      funext fun I => congrArg weight I.prop
    rw [h, tsum_const, nsmul_eq_mul]
    simp [F, weight, div_eq_mul_inv]
  rw [he, Complex.ofReal_re]

theorem bounds (code : Ideal (𝓞 E) → Fin (finrank ℚ E) → ℕ)
    (hinj : Set.InjOn code {I | I ≠ ⊥})
    (hprod : ∀ I, I ≠ ⊥ → ∏ i, code I i = I.absNorm) :
    1 ≤ (dedekindZeta E 2).re ∧ (dedekindZeta E 2).re ≤ 2 ^ finrank ℚ E := by
  have h := partial_bound (fun I : Ideal (𝓞 E) => I.absNorm) code
    (hinj.mono fun _ h => mt Ideal.absNorm_eq_zero_iff.mpr h)
    (fun I hI => hprod I (mt Ideal.absNorm_eq_zero_iff.mpr hI))
  have hn : 0 ≤ (fun I : Ideal (𝓞 E) => weight I.absNorm) := fun _ => weight_nonneg _
  have hs := summable_of_sum_le hn h
  rw [series E hs]
  refine ⟨?_, hs.tsum_le_of_sum_le h⟩
  simpa [weight] using hs.le_tsum ⊤ (fun _ _ => weight_nonneg _)

end Density.Zeta
