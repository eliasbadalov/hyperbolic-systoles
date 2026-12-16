import EveryGenus37.BoundsSpacing
import EveryGenus37.BoundsBump

/-! Choose half the specified halfwidths and a single positive bump
radius. Every integer in the expanded support belongs to the original box. -/
noncomputable section
namespace EveryGenus37.Bounds
open Density.Box NumberField Module Finset Real
open scoped NumberField Classical

variable {E : Type} [Field E] [NumberField E]

theorem coordinate_box (σ₀ : Place E) {n : ℕ} (hn : finrank ℚ E = n)
    {a d v : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∃ (c w : Place E → ℝ) (δ : ℝ), 0 < δ ∧ (∀ i, 0 < w i) ∧
      (2 : ℝ) ^ ((n : ℝ) * v) / 4000 ^ n ≤ ∏ i, w i ∧
      ∀ z : 𝓞 E, inBox c w δ z →
        (wideM n a d v ≤ emb z σ₀ ∧ emb z σ₀ ≤ 2 * wideM n a d v) ∧
        ∀ σ, σ ≠ σ₀ → compactN a ≤ d * emb z σ ∧
          d * emb z σ ≤ 1001 / 1000 * compactN a := by
  let Y := wideM n a d v
  let X := compactN a / d
  have hy : 0 < Y := wide_pos ha hd
  have hx : 0 < X := by unfold X compactN; positivity
  let c (σ : Place E) := if σ = σ₀ then 3 * Y / 2 else 2001 * X / 2000
  let w (σ : Place E) := if σ = σ₀ then Y / 4 else X / 4000
  let δ := min (Y / 4) (X / 4000)
  have card : Fintype.card (Place E) = n := (Embeddings.card E ℂ).trans hn
  refine ⟨c,w,δ, lt_min (by positivity) (by positivity), ?_, ?_, ?_⟩
  · intro i
    unfold w
    split <;> positivity
  · have hn' : 0 < n := by rw [← hn]; exact finrank_pos
    have he : ∏ i ∈ univ.erase σ₀, w i = (X / 4000) ^ (n - 1) := by
      calc
        _ = ∏ _i ∈ univ.erase σ₀, X / 4000 := prod_congr rfl (fun i hi =>
          ite_eq_right (mem_erase.mp hi).1)
        _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ σ₀), card_univ, card]
    rw [← mul_prod_erase _ _ (mem_univ σ₀), he, show w σ₀ = Y / 4 by simp [w]]
    exact halfwidth_volume hn' ha hd
  intro z hz
  constructor
  · have h := hz σ₀
    simp only [w,c,ite_true] at h
    change Y ≤ _ ∧ _ ≤ 2 * Y
    have hδ : δ ≤ Y / 4 := min_le_left _ _
    constructor <;> linarith [abs_lt.mp h]
  · intro σ ne
    have h := hz σ
    simp only [w,c,ite_eq_right ne] at h
    have hδ : δ ≤ X / 4000 := min_le_right _ _
    have he : d * X = compactN a := mul_div_cancel₀ _ hd.ne'
    obtain ⟨p,q⟩ := abs_lt.mp h
    have l := mul_le_mul_of_nonneg_left (show X ≤ emb z σ by linarith) hd.le
    have u := mul_le_mul_of_nonneg_left (show emb z σ ≤ 1001/1000 * X by linarith) hd.le
    constructor <;> linarith only [he,l,u]

theorem coordinates_norm [IsTotallyReal E] (σ₀ : Place E) {n : ℕ} (hn : finrank ℚ E = n)
    {a t ν : ℝ} {d : ℕ} (ha : 0 < a) (hd : 0 < d) (mark : log d = ν * log 2)
    (z : 𝓞 E)
    (wide : wideM n a d (t + 200 - ν) ≤ emb z σ₀ ∧ emb z σ₀ ≤ 2 * wideM n a d (t + 200 - ν))
    (compact : ∀ σ, σ ≠ σ₀ → compactN a ≤ d * emb z σ ∧ d * emb z σ ≤ 1001 / 1000 * compactN a) :
    t + 200 ≤ bits n |(Algebra.norm ℚ ((d : E) * (z : E)) : ℝ)| ∧
    bits n |(Algebra.norm ℚ ((d : E) * (z : E)) : ℝ)| ≤ t + 201 := by
  let S := univ.erase σ₀
  have card : Fintype.card S + 1 = n := by
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ σ₀), card_univ,
      show Fintype.card (Place E) = _ from Embeddings.card E ℂ, Nat.sub_add_cancel finrank_pos]
    exact hn
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let X (σ : Place E) := d * emb z σ
  have pos (σ : Place E) : 0 < X σ := by
    by_cases e : σ = σ₀
    · subst σ
      exact mul_pos hd' ((wide_pos ha hd').trans_le wide.1)
    · exact lt_of_lt_of_le (by unfold compactN; positivity) (compact σ e).1
  have he : |(Algebra.norm ℚ ((d : E) * (z : E)) : ℝ)| = X σ₀ * ∏ σ : S, X σ := by
    rw [norm_real, ← mul_prod_erase _ _ (mem_univ σ₀)]
    have eq (σ : Place E) : |(σ ((d : E) * (z : E))).re| = X σ := by
      rw [← abs_of_pos (pos σ)]
      simp [X,emb,Complex.mul_re]
    simp_rw [eq]
    rw [show (∏ σ : S, X σ) = ∏ σ ∈ S, X σ from prod_attach S X]
  rw [he]
  apply box_norm card ha hd' mark (mul_le_mul_of_nonneg_left wide.1 hd'.le)
  · linarith only [mul_le_mul_of_nonneg_left wide.2 hd'.le]
  · exact fun σ => (compact σ (mem_erase.mp σ.prop).1).1
  · exact fun σ => (compact σ (mem_erase.mp σ.prop).1).2

theorem deletion_eval {d q : ℕ} (h : q ∣ d) (z : 𝓞 E) (σ : Place E) :
    emb (((d/q : ℕ) : 𝓞 E) * z) σ = d * emb z σ / q := by
  simp [emb, Complex.mul_re, Nat.cast_div_charZero h]
  ring

theorem coordinates_deletion (σ₀ : Place E) {n : ℕ} (hn : finrank ℚ E = n)
    (hn' : 3 ≤ n) {a g ν : ℝ} {d : ℕ}
    (l : 28300000 ≤ level n g) (ha : 0 < a) (hsq : a ^ 2 = 4 * (2 : ℝ) ^ 240 / 3)
    (hd : 0 < d) (mark : log d = ν * log 2) (z : 𝓞 E)
    (wide : wideM n a d (level n g + 200 - ν) ≤ emb z σ₀ ∧
      emb z σ₀ ≤ 2 * wideM n a d (level n g + 200 - ν))
    (compact : ∀ σ, σ ≠ σ₀ → compactN a ≤ d * emb z σ ∧ d * emb z σ ≤ 1001 / 1000 * compactN a)
    (q : ℕ) (hq : 0 < q) (hq' : q ≤ 2 ^ 54) (div : q ∣ d) :
    2 ≤ emb (((d/q : ℕ) : 𝓞 E) * z) σ₀ ∧
    alpha * log g + 1 ≤ 4 * log (emb (((d/q : ℕ) : 𝓞 E) * z) σ₀) ∧
    ∀ σ, σ ≠ σ₀ → a ≤ emb (((d/q : ℕ) : 𝓞 E) * z) σ := by
  let S := univ.erase σ₀
  have card : Fintype.card S + 1 = n := by
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ σ₀), card_univ,
      show Fintype.card (Place E) = _ from Embeddings.card E ℂ, Nat.sub_add_cancel finrank_pos]
    exact hn
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have qp : 0 < (q : ℝ) := by exact_mod_cast hq
  have qu : (q : ℝ) ≤ 2 ^ 54 := by exact_mod_cast hq'
  have hw : 0 < d * emb z σ₀ := mul_pos hd' ((wide_pos ha hd').trans_le wide.1)
  let X (σ : S) := d * emb z σ.val
  have lo (σ : S) : compactN a ≤ X σ := (compact σ (mem_erase.mp σ.prop).1).1
  have hi (σ : S) : X σ ≤ 1001 / 1000 * compactN a := (compact σ (mem_erase.mp σ.prop).1).2
  have vol := box_norm card ha hd' mark (mul_le_mul_of_nonneg_left wide.1 hd'.le)
    (by linarith only [mul_le_mul_of_nonneg_left wide.2 hd'.le]) lo hi
  have coord := place_bound card ha hsq hw lo hi vol.1 qp qu
  obtain ⟨p,h⟩ := donor_place hn' l (div_pos hw qp) coord
  simp_rw [deletion_eval div]
  exact ⟨p,h,fun σ ne => deleted_compact ha (compact σ ne).1 qp qu⟩

end EveryGenus37.Bounds
