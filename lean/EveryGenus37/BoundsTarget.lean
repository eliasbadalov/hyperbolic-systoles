import EveryGenus37.BoundsVolumes
import EveryGenus37.BoundsCoordinates

/-! Target-specific selection, uniform in the field, active marks,
row residue rings and the conditioning ideal at each large degree. -/
noncomputable section
namespace EveryGenus37.Bounds
open Density.Box NumberField Module Filter Finset Real
open scoped NumberField Classical

theorem target_sample (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (E R I : Type) [Field E] [NumberField E] [IsTotallyReal E]
        [Fintype R] [Nonempty R] [Fintype I] (A : R → Type)
        [∀ j, CommRing (A j)] [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
        (σ₀ : Place E) (J : Ideal (𝓞 E)) (D d : ℕ) (a g ν : ℝ)
        (σ : ∀ j, I → 𝓞 E →+* A j),
      finrank ℚ E = n → 0 < J.absNorm → (J.absNorm : ℝ) ≤ C * 6 ^ n →
      (discr E).natAbs ≤ 2 ^ (D * n) →
      (D : ℝ) + 20 ≤ level n g + 200 - ν →
      28300000 ≤ level n g → 0 < d → log d = ν * log 2 →
      0 < a → a ^ 2 = 4 * (2 : ℝ) ^ 240 / 3 →
      Fintype.card I = 2 ^ 240 →
      2 * (Fintype.card R * Fintype.card I) = n * count (level n g) →
      (∀ j, RingBounds (A j)) →
      (∀ j k, Function.Surjective (σ j k)) →
      (∀ j k, IsCoprime J (RingHom.ker (σ j k))) →
      (∀ j, Pairwise fun k l => IsCoprime (RingHom.ker (σ j k)) (RingHom.ker (σ j l))) →
      ∃ (z : 𝓞 E) (p : R → ℕ) (i : ∀ j, A j) (f : ∀ j, Fin (p j) → Bool → I),
        z - 1 ∈ J ∧
        (level n g + 200 ≤ bits n |(Algebra.norm ℚ ((d : E) * (z : E)) : ℝ)| ∧
         bits n |(Algebra.norm ℚ ((d : E) * (z : E)) : ℝ)| ≤ level n g + 201) ∧
        (∀ q : ℕ, 0 < q → q ≤ 2 ^ 54 → q ∣ d →
          2 ≤ emb (((d/q : ℕ) : 𝓞 E) * z) σ₀ ∧
          alpha * log g + 1 ≤ 4 * log (emb (((d/q : ℕ) : 𝓞 E) * z) σ₀) ∧
          ∀ τ, τ ≠ σ₀ → a ≤ emb (((d/q : ℕ) : 𝓞 E) * z) τ) ∧
        (∀ j, i j ^ 2 = -1) ∧
        (∀ j x y b c, f j x b = f j y c → x = y ∧ b = c) ∧
        (∀ j x b, IsUnit (σ j (f j x b) z)) ∧
        (∀ j x, σ j (f j x false) z = i j * σ j (f j x true) z ∨
          σ j (f j x false) z = -(i j * σ j (f j x true) z)) ∧
        ∀ keep : Finset R, 2 * (keepᶜ.card * Fintype.card I) ≤ n →
          ∃ h : Fin (pairs n (level n g)) → (Σ j : keep, Fin (p j)), Function.Injective h := by
  filter_upwards [volume_threshold C, eventually_ge_atTop 7] with n vol hn
  intro E R I _ _ _ _ _ _ A _ _ _ σ₀ J D d a g ν σ deg hj cap hD v l hd mark ha hsq hr
    slots spec surj cop disj
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨c,w,δ,hδ,hw,prod,coord⟩ :=
    coordinate_box (v := level n g + 200 - ν) σ₀ deg ha hd'
  have discr_bound : ((discr E).natAbs : ℝ) ≤ 2 ^ ((n : ℝ) * (D : ℝ)) := by
    rw [mul_comm, ← Nat.cast_mul, rpow_natCast]
    exact_mod_cast hD
  have sp := vol E deg w J D _ hj cap discr_bound v prod
  have n7 : 7 ≤ finrank ℚ E := deg.symm ▸ hn
  have cnt : 2 * (Fintype.card R * Fintype.card I) = finrank ℚ E * count (level n g) := by
    rw [deg, slots]
  obtain ⟨z,p,i,f,box,cong,root,inj,unit,sign,ret⟩ :=
    sample_rows A c w hw hδ n7 J sp.base hr cnt spec σ surj cop disj
      (fun j k => sp.one _ (surj j k) (spec j))
      (fun j k m _ => sp.two _ _ (surj j k) (surj j m) (spec j))
  obtain ⟨wide,compact⟩ := coord z box
  rw [deg] at ret
  exact ⟨z,p,i,f,cong,coordinates_norm σ₀ deg ha hd mark z wide compact,
    coordinates_deletion σ₀ deg (by omega) l ha hsq hd mark z wide compact,
    root,inj,unit,sign,ret⟩

end EveryGenus37.Bounds
