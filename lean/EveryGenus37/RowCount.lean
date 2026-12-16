import EveryGenus37.TraceQuatCounts

open NumberField Finset
open scoped NumberField Classical
namespace EveryGenus37
open Trace
attribute [local instance] integersInfinite

variable {K : Type} [Field K] [NumberField K] {k n : ℕ}
    {H : Type} [Fintype H]

theorem row_count (b : 𝓞 K) (p e : Fin k → ℕ)
    (Q : Fin k → H → Ideal (𝓞 K)) [∀ i j, (Q i j).IsMaximal]
    (v : Fin k → H → ℕ) (ho : ∀ i j, (2 : 𝓞 K) ∉ Q i j)
    (hn : n = 2 * Fintype.card H)
    (hQ : ∀ i j, (Q i j).absNorm = p i ^ 2) (hp : ∀ i, p i < 2^27)
    (he : ∀ i, 1 ≤ e i ∧ e i ≤ 2) :
    let countAt (i : Fin k) (d : ℕ) := ∏ j, orderCard (Q i j) b (v i j + d)
    ∃ row bare U : Fin k → ℕ, (∀ i, row i = bare i * U i) ∧
      (∀ i, p i ^ (n * (3 * e i - 2)) ∣ U i) ∧ (∀ i, U i ≤ 2^(162*n)) ∧
      (∏ i, countAt i (if i ∈ (univ : Finset (Fin k)) then e i else 0)) = (∏ i, row i) ∧
      ∀ i, (∏ l, countAt l (if l ∈ (univ.erase i) then e l else 0)) =
        (∏ j ∈ univ.erase i, row j) * bare i := by
  let row := fun i => ∏ j, orderCard (Q i j) b (v i j + e i)
  let bare := fun i => ∏ j, orderCard (Q i j) b (v i j)
  choose U hU hd hl using fun i =>
    order_row_ratio b hn (Q i) (ho i) (hQ i) (hp i) (he i).1 (he i).2 (v i)
  let countAt := fun i d => ∏ j, orderCard (Q i j) b (v i j + d)
  refine ⟨row,bare,U,hU,hd,hl,?_,?_⟩
  · simp only [mem_univ,↓reduceIte]
    rfl
  · intro i
    change (∏ l, countAt l (if l ∈ univ.erase i then e l else 0)) = _
    rw [← prod_erase_mul _ (fun l => countAt l (if l ∈ univ.erase i then e l else 0))
      (mem_univ i)]
    congr 1
    · exact prod_congr rfl fun l hl => by rw [ite_eq_left hl]
    · simp only [notMem_erase,↓reduceIte]
      rfl

/-- The cost of all rows on the full slot type, regrouped by rational
prime first. Both profiles use the same outside cost. -/
theorem count_parts {a : ℕ} {W D I : Type} [Fintype W] [Fintype D] [Fintype I]
    (f : W ⊕ D ⊕ ((Fin k × Fin a) × I) → ℕ) :
    (∏ x, f x) = ((∏ w, f (.inl w)) * (∏ d, f (.inr (.inl d)))) *
      ∏ i : Fin k, ∏ z : Fin a × I, f (.inr (.inr ((i,z.1),z.2))) := by
  simp only [Fintype.prod_sum_type,Fintype.prod_prod_type,mul_assoc]

end EveryGenus37
