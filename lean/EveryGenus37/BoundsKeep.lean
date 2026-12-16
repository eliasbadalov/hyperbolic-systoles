import EveryGenus37.BoundsCosts
import EveryGenus37.BoundsKernel
import EveryGenus37.TraceSplit

/-! Removing one rational mark removes a whole fibre of rows, and
divides the archimedean level by at most the square of that prime. -/
namespace EveryGenus37.Bounds
open Finset NumberField Trace Module
open scoped NumberField

variable {k n : ℕ}

theorem kept_divisor (p e : Fin k → ℕ) (T : Finset (Fin k)) (hp : ∀ i, 0 < p i)
    (h27 : ∀ i, p i < 2 ^ 27) (he : ∀ i, e i ≤ 2) (hT : Tᶜ.card ≤ 1) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2 ^ 54 ∧ q ∣ (∏ i, p i ^ e i) ∧
      (∏ i, p i ^ e i) / q = ∏ i ∈ T, p i ^ e i := by
  let q := ∏ i ∈ Tᶜ, p i ^ e i
  have hq : 0 < q := prod_pos fun i _ => pow_pos (hp i) _
  have h : (∏ i ∈ T, p i ^ e i) * q = ∏ i, p i ^ e i :=
    prod_mul_prod_compl T (fun i => p i ^ e i)
  refine ⟨q, hq, ?_, ⟨_, h.symm.trans (Nat.mul_comm _ _)⟩, ?_⟩
  · calc
      q ≤ ∏ _i ∈ Tᶜ, (2 : ℕ) ^ 54 := by
        refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => ?_
        exact (Nat.pow_le_pow_right (hp i) (he i)).trans (Nat.pow_le_pow_left (h27 i).le 2)
      _ ≤ 2 ^ 54 := by
        rw [prod_const]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2 ^ 54) hT).trans (pow_one _).le
  · rw [← h, Nat.mul_div_cancel _ hq]

theorem kept_card (a : ℕ) (I : Type) [Fintype I] (T : Finset (Fin k)) (hT : Tᶜ.card ≤ 1)
    (hn : n = 2 * (a * Fintype.card I)) :
    let keep := (univ : Finset (Fin k × Fin a)).filter (fun j => j.1 ∈ T)
    2 * (keepᶜ.card * Fintype.card I) ≤ n := by
  intro keep
  have hc : keepᶜ = Tᶜ ×ˢ (univ : Finset (Fin a)) := by
    ext j
    simp [keep]
  rw [hc, card_product, card_univ, Fintype.card_fin, hn]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right a hT).trans
    (one_mul a).le))

variable {F K : Type} [Field F] [Field K]
  [IsTotallyReal K] [Algebra F K]

theorem kept_bounds (p e : Fin k → ℕ) (T : Finset (Fin k)) (hp : ∀ i, 0 < p i)
    (h27 : ∀ i, p i < 2 ^ 27) (he : ∀ i, e i ≤ 2) (hT : Tᶜ.card ≤ 1)
    (hdeg : finrank F K = 2 ^ 240) {a g : ℝ} (ha : 0 < a)
    (hsq : a ^ 2 = 4 * (2 : ℝ) ^ 240 / 3)
    {M : 𝓞 K} {σ₀ : K →+* ℂ}
    (coords : ∀ q : ℕ, 0 < q → q ≤ 2 ^ 54 → q ∣ (∏ i, p i ^ e i) →
      2 ≤ emb ((((∏ i, p i ^ e i) / q : ℕ) : 𝓞 K) * M) σ₀ ∧
      alpha * Real.log g + 1 ≤ 4 * Real.log (emb ((((∏ i, p i ^ e i) / q : ℕ) : 𝓞 K) * M) σ₀) ∧
      ∀ τ, τ ≠ σ₀ → a ≤ emb ((((∏ i, p i ^ e i) / q : ℕ) : 𝓞 K) * M) τ) :
    let C := ((∏ i ∈ T, p i ^ e i : ℕ) : 𝓞 F)
    let d := algebraMap F K (C : F) * (M : K)
    (∀ ρ : K →+* ℂ, ρ ≠ σ₀ → 4 * (finrank F K : ℝ) ≤ 3 * atReal ρ d ^ 2) ∧
    2 ≤ atReal σ₀ d ∧ alpha * Real.log g + 1 ≤ 4 * Real.log (atReal σ₀ d) := by
  intro C d
  obtain ⟨q,hq,hu,hd,hdiv⟩ := kept_divisor p e T hp h27 he hT
  have hc := coords q hq hu hd
  have h (ρ : K →+* ℂ) :
      emb (((∏ i ∈ T, p i ^ e i : ℕ) : 𝓞 K) * M) ρ = atReal ρ d := by
    have eq : ((((∏ i ∈ T, p i ^ e i : ℕ) : 𝓞 K) * M : 𝓞 K) : K) = d := by
      simp [d, C]
    unfold emb
    rw [eq, ← atReal_coe, Complex.ofReal_re]
  simp_rw [hdiv, h] at hc
  refine ⟨fun ρ hρ => ?_, hc.1, hc.2.1⟩
  have hs := pow_le_pow_left₀ ha.le (hc.2.2 ρ hρ) 2
  rw [hdeg, Nat.cast_pow, Nat.cast_ofNat]
  linarith only [hsq, hs]

end EveryGenus37.Bounds
