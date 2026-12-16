import Density.Tower

/-! Closed product formulae for the marked rows, both over the base and
over the extension, including the additional detector factors. -/
namespace EveryGenus37.Bounds
open Density NumberField Finset
open scoped NumberField

variable {k a : ℕ} {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

theorem rational_product (F : Type) [Field F] [NumberField F]
    (p e : Fin k → ℕ) (T : Finset (Fin k)) :
    Ideal.span {((∏ i ∈ T, p i ^ e i : ℕ) : 𝓞 F)} =
      ∏ i ∈ T, primeIdealOf F (p i) ^ e i := by
  rw [Nat.cast_prod, ← Ideal.prod_span_singleton]
  simp only [Nat.cast_pow, primeIdealOf, Ideal.span_singleton_pow]

theorem marked_product (P : Fin k → Fin a → Ideal (𝓞 F)) (p e : Fin k → ℕ)
    (T : Finset (Fin k)) (hP : ∀ l, ∏ j, P l j = primeIdealOf F (p l)) :
    Ideal.span {((∏ i ∈ T, p i ^ e i : ℕ) : 𝓞 F)} =
      ∏ j : T × Fin a, P j.1 j.2 ^ e j.1 := by
  rw [rational_product, Fintype.prod_prod_type]
  simp_rw [prod_pow, hP]
  exact (prod_coe_sort T (fun i => primeIdealOf F (p i) ^ e i)).symm

theorem marked_square (P : Fin k → Fin a → Ideal (𝓞 F)) (p e : Fin k → ℕ)
    (T : Finset (Fin k)) (hP : ∀ l, ∏ j, P l j = primeIdealOf F (p l)) :
    Ideal.span {((∏ i ∈ T, p i ^ e i : ℕ) : 𝓞 F) ^ 2} =
      ∏ j : T × Fin a, P j.1 j.2 ^ (2 * e j.1) := by
  rw [← Ideal.span_singleton_pow, marked_product P p e T hP, ← prod_pow]
  exact prod_congr rfl fun j _ => by rw [← pow_mul, Nat.mul_comm]

def extraDepth (W D : Type) {k a : ℕ} (I : Type) (e : Fin k → ℕ) (T : Finset (Fin k)) :
    W ⊕ D ⊕ ((Fin k × Fin a) × I) → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr ((l,_),_)) => if l ∈ T then e l else 0

variable {W D I : Type} [Fintype W] [Fintype D] [Fintype I]

theorem extra_product (A : W ⊕ D ⊕ ((Fin k × Fin a) × I) → Ideal (𝓞 K))
    (p e : Fin k → ℕ) (T : Finset (Fin k))
    (hA : ∀ l, ∏ j, ∏ i, A (.inr (.inr ((l,j),i))) = primeIdealOf K (p l)) :
    (∏ j, A j ^ extraDepth W D I e T j) =
      (∏ i : D, A (.inr (.inl i))) * Ideal.span {((∏ i ∈ T, p i ^ e i : ℕ) : 𝓞 K)} := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, rational_product]
  simp only [extraDepth, pow_zero, prod_const_one, pow_one, one_mul]
  congr 1
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type,
    ← prod_ite_mem_eq T (fun l => primeIdealOf K (p l) ^ e l)]
  refine prod_congr rfl fun l _ => ?_
  by_cases h : l ∈ T
  · simp only [ite_eq_left h, prod_pow, hA]
  · simp only [ite_eq_right h, pow_zero, prod_const_one]

theorem level_product (A : W ⊕ D ⊕ ((Fin k × Fin a) × I) → Ideal (𝓞 K))
    (p e : Fin k → ℕ) (T : Finset (Fin k)) {M : 𝓞 K}
    (v : W ⊕ D ⊕ ((Fin k × Fin a) × I) → ℕ)
    (hA : ∀ l, ∏ j, ∏ i, A (.inr (.inr ((l,j),i))) = primeIdealOf K (p l))
    (hM : Ideal.span {M} = ∏ j, A j ^ v j) :
    (∏ j, A j ^ (v j + extraDepth W D I e T j)) =
      Ideal.span {((∏ i ∈ T, p i ^ e i : ℕ) : 𝓞 K) * M} *
        (∏ i : D, A (.inr (.inl i))) := by
  simp_rw [pow_add]
  rw [prod_mul_distrib, ← hM, extra_product A p e T hA, ← Ideal.span_singleton_mul_span_singleton]
  ac_rfl

end EveryGenus37.Bounds
