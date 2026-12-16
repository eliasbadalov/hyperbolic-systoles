import EveryGenus37.Realize
import EveryGenus37.RowCount
import EveryGenus37.BoundsProducts
import EveryGenus37.BoundsDepth
import EveryGenus37.TraceProfileBound

/-! The full marked product and the products with one prime removed
use the same detector and the same unmarked levels. -/

namespace EveryGenus37.Trace

open Bounds Density NumberField Module Finset
open scoped Classical
attribute [local instance] integersInfinite

variable {K : Type} [Field K] [NumberField K]
    {W D I : Type} [Fintype W] [Fintype D] [Fintype I] {k a : ℕ}

omit [NumberField K] in
private theorem count_split (b : 𝓞 K)
    (Q : W ⊕ D ⊕ ((Fin k × Fin a) × I) → Ideal (𝓞 K))
    (v : W ⊕ D ⊕ ((Fin k × Fin a) × I) → ℕ) (e : Fin k → ℕ) (T : Finset (Fin k)) :
    (∏ j, orderCard (Q j) b (v j + extraDepth W D I e T j)) =
      ((∏ w, orderCard (Q (.inl w)) b (v (.inl w) + 0)) *
       (∏ d, orderCard (Q (.inr (.inl d))) b (v (.inr (.inl d)) + 1))) *
      ∏ i : Fin k, ∏ z : Fin a × I,
        orderCard (Q (.inr (.inr ((i,z.1),z.2)))) b
          (v (.inr (.inr ((i,z.1),z.2))) + if i ∈ T then e i else 0) :=
  count_parts (fun j => orderCard (Q j) b (v j + extraDepth W D I e T j))

theorem detector_product {n : ℕ} (h : 162 * Fintype.card D ≤ n)
    (Q : D → Ideal (𝓞 K)) (hQ : ∀ i, (Q i).absNorm ≤ 2 ^ 54) :
    Ideal.absNorm (∏ i, Q i) ^ 3 ≤ 2 ^ n := by
  apply detector_cost h
  rw [map_prod]
  have hp := prod_le_prod₀ (s := univ) (f := fun i => (Q i).absNorm)
    (g := fun _ => 2 ^ 54) (fun _ _ => Nat.zero_le _) (fun i _ => hQ i)
  rwa [prod_const, card_univ, ← pow_mul] at hp

theorem profiles_of_counts [IsTotallyReal K] {σ₀ : K →+* ℂ} {b M : 𝓞 K}
    (s : Quat.Signature σ₀ (-1) b) {n g r : ℕ} (p e : Fin k → ℕ)
    (Q : W ⊕ D ⊕ ((Fin k × Fin a) × I) → Ideal (𝓞 K)) [∀ i, (Q i).IsMaximal]
    (v : W ⊕ D ⊕ ((Fin k × Fin a) × I) → ℕ)
    (hn : finrank ℚ K = n) (hc : n = 2 * Fintype.card (Fin a × I))
    (hD : 162 * Fintype.card D ≤ n) (hq : ∀ i, (Q (.inr (.inl i))).absNorm ≤ 2 ^ 54)
    (hr : r ≤ 22366) (hd : (discr K).natAbs ≤ 2 ^ (r * n))
    (hb0 : b ≠ 0) (hb : (Ideal.absNorm (Ideal.span {b}) : ℝ) ≤
      2 ^ finrank ℚ K * Real.sqrt (discr K).natAbs)
    (hQ : Function.Injective Q) (ho : ∀ i, (2 : 𝓞 K) ∉ Q i)
    (hp : ∀ i, (p i).Prime) (hp' : ∀ i, p i < 2 ^ 27)
    (he : ∀ i, 1 ≤ e i ∧ e i ≤ 2)
    (hN : ∀ l j i, (Q (.inr (.inr ((l,j),i)))).absNorm = p l ^ 2)
    (hA : ∀ l, ∏ j, ∏ i, Q (.inr (.inr ((l,j),i))) = primeIdealOf K (p l))
    (hM0 : M ≠ 0) (hM : Ideal.span {M} = ∏ j, Q j ^ v j)
    (hbits : bits n |(Algebra.norm ℚ (((∏ i, p i ^ e i : ℕ) : K) * (M : K)) : ℝ)| ≤
      level n g + 201)
    (hgap : ∀ T : Finset (Fin k), Tᶜ.card ≤ 1 →
      LocalGap s (pairs n (level n g))
        (∏ i, orderCard (Q i) b (v i + extraDepth W D I e T i)) (lengthGoal g)) :
    Profiles s g n p e := by
  let R := fun (i : Fin k) (z : Fin a × I) => Q (.inr (.inr ((i,z.1),z.2)))
  let V := fun (i : Fin k) (z : Fin a × I) => v (.inr (.inr ((i,z.1),z.2)))
  have : ∀ i z, (R i z).IsMaximal := fun i z => by unfold R; infer_instance
  obtain ⟨row, bare, U, hrow, hdiv, _, hanchor, hdel⟩ :=
    row_count b p e R V (fun _ _ => ho _) hc (fun i z => hN i z.1 z.2) hp' he
  let C := (∏ w, orderCard (Q (.inl w)) b (v (.inl w) + 0)) *
    (∏ d, orderCard (Q (.inr (.inl d))) b (v (.inr (.inl d)) + 1))
  let d := ∏ i, p i ^ e i
  let N := Ideal.absNorm (Ideal.span {(d : 𝓞 K) * M})
  have hpos : 0 < d := prod_pos (fun i _ => pow_pos (hp i).pos _)
  have hN0 : 0 < N := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
    (mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero (by exact_mod_cast hpos.ne') hM0)))
  have hv : bits n N ≤ level n g + 201 := by
    unfold N
    rw [norm_span]
    exact hbits
  have ha : (∏ j, orderCard (Q j) b (v j + extraDepth W D I e univ j)) =
      C * ∏ i, row i := (count_split b Q v e univ).trans (congrArg (C * ·) hanchor)
  have hdet := detector_product hD (fun i => Q (.inr (.inl i))) hq
  have hu := order_profile_bound Q hQ ho hr (by rw [hn]; exact hd) hb0 hb
    (fun j => v j + extraDepth W D I e univ j) (level_product Q p e univ v hA hM)
    (by rw [hn]; exact hdet)
  rw [ha, hn] at hu
  refine ⟨N, C, row, bare, U, hN0, hv, hu, hrow, hdiv, ?_, ?_⟩
  · rw [← ha]
    exact hgap univ (by simp)
  intro i
  have hdel' : (∏ j, orderCard (Q j) b (v j + extraDepth W D I e (univ.erase i) j)) =
      C * ((∏ j ∈ univ.erase i, row j) * bare i) :=
    (count_split b Q v e (univ.erase i)).trans (congrArg (C * ·) (hdel i))
  rw [← hdel']
  exact hgap (univ.erase i) (by simp [compl_erase])

end EveryGenus37.Trace
