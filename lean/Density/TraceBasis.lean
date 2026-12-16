import Density.DualNorm

open NumberField Module Finset
open scoped NumberField nonZeroDivisors Classical
noncomputable section
namespace Density.Box

variable {E : Type} [Field E] [NumberField E]

abbrev Place (E : Type) [Field E] := E →+* ℂ

def lin (b : Basis (Place E) ℚ E) (n : Place E → ℤ) := ∑ i, n i • b i

theorem lin_mem (b : Basis (Place E) ℚ E) (n : Place E → ℤ) :
    lin b n ∈ Submodule.span ℤ (Set.range b) := by
  apply Submodule.sum_mem
  exact fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem lin_ne (b : Basis (Place E) ℚ E) {n : Place E → ℤ} (hn : n ≠ 0) :
    lin b n ≠ 0 := by
  intro he
  have h : ∑ i, (n i : ℚ) • b i = 0 := by
    simpa only [lin,Int.cast_smul_eq_zsmul] using he
  apply hn
  funext i
  exact_mod_cast (Fintype.linearIndependent_iff.mp b.linearIndependent _ h i)

theorem embed_lin (b : Basis (Place E) ℚ E) (n : Place E → ℤ) (σ : Place E) :
    (σ (lin b n)).re = ∑ i, (n i : ℝ) * (σ (b i)).re := by
  simp [lin,map_sum,Complex.re_sum,zsmul_eq_mul]

variable [IsTotallyReal E]

theorem norm_real (y : E) :
    |(Algebra.norm ℚ y:ℝ)| = ∏ σ : Place E, |(σ y).re| := by
  have h := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ y)
  rw [norm_prod, ← Fintype.prod_equiv (RingHom.equivRatAlgHom E ℂ)
    (fun f => ‖f y‖) (fun φ => ‖φ y‖) (by intro; rfl)] at h
  have ha : ‖algebraMap ℚ ℂ (Algebra.norm ℚ y)‖ = |(Algebra.norm ℚ y:ℝ)| := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_ratCast]
    rfl
  rw [← ha,h]
  refine prod_congr rfl fun σ _ => ?_
  have hr : ((σ y).re:ℂ) = σ y := (IsTotallyReal.complexEmbedding_isReal σ).coe_embedding_apply y
  rw [← Real.norm_eq_abs,← Complex.norm_real,hr]

theorem trace_real (x y : E) :
    (Algebra.trace ℚ E (x*y):ℝ) = ∑ σ : Place E, (σ x).re * (σ y).re := by
  have h := trace_eq_sum_embeddings ℂ (K := ℚ) (x := x*y)
  rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom E ℂ)
    (fun f => f (x*y)) (fun φ => φ (x*y)) (by intro; rfl)] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast, Complex.ofReal_sum]
  change algebraMap ℚ ℂ _ = _
  rw [h]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_mul,Complex.ofReal_mul,
    show ((σ x).re:ℂ) = σ x from (IsTotallyReal.complexEmbedding_isReal σ).coe_embedding_apply x,
    show ((σ y).re:ℂ) = σ y from (IsTotallyReal.complexEmbedding_isReal σ).coe_embedding_apply y]

def dualMatrix (b : Basis (Place E) ℚ E) : Matrix (Place E) (Place E) ℝ :=
  Matrix.of fun i σ => (σ (b.traceDual i)).re

def primalMatrix (b : Basis (Place E) ℚ E) : Matrix (Place E) (Place E) ℝ :=
  Matrix.of fun σ i => (σ (b i)).re

theorem dual_inverse (b : Basis (Place E) ℚ E) : dualMatrix b * primalMatrix b = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ σ : Place E, (σ (b.traceDual i)).re * (σ (b j)).re = _
  rw [← trace_real,b.trace_traceDual_mul]
  by_cases h : i = j <;> simp [h,eq_comm]

theorem norm_separation {I : Ideal (𝓞 E)} (hI : I ≠ ⊥)
    (b : Basis (Place E) ℚ E)
    (hb : ((I : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E).restrictScalars ℤ =
      Submodule.span ℤ (Set.range b)) (n : Place E → ℤ) (hn : n ≠ 0) :
    (1:ℝ) ≤ (discr E).natAbs * (I.absNorm:ℝ) *
      ∏ σ, |∑ i, (n i:ℝ) * dualMatrix b i σ| := by
  have hnI : (I : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := by simpa using hI
  have hlin : lin b.traceDual n ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 E)⁰ E) := by
    have he := Submodule.traceDual_span_of_basis ℤ _ b hb
    rw [← FractionalIdeal.coe_dual ℤ ℚ hnI] at he
    have ht := lin_mem b.traceDual n
    rw [← he] at ht
    exact ht
  have ht := dual_norm hI hlin (lin_ne b.traceDual hn)
  simp only [norm_real,embed_lin] at ht
  exact ht

end Density.Box
