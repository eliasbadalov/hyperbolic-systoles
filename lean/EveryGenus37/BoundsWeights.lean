import EveryGenus37.BoundsResidues
import EveryGenus37.BoundsConditional
import EveryGenus37.BoundsCRT

/-! A common conditioned distribution on actual field integers. The
conditioning ideal is arbitrary, including detector and ramifier factors.
Observation by the product of any two split slots uses the same weights. -/
noncomputable section
namespace EveryGenus37.Bounds
open Density.Box NumberField Module Finset
open scoped NumberField Classical

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]

def spaced (w : Place E → ℝ) (I : Ideal (𝓞 E)) : Prop :=
  I ≠ ⊥ ∧ (12 : ℝ) ^ finrank ℚ E ≤
    (∏ i, w i) / ((discr E).natAbs * (I.absNorm : ℝ))

theorem conditioned_sample (c w : Place E → ℝ) (hw : ∀ i, 0 < w i) {δ : ℝ} (hd : 0 < δ)
    (hn : 7 ≤ finrank ℚ E) (J : Ideal (𝓞 E)) (hj : spaced w J) :
    ∃ (T : Finset (𝓞 E)) (p : T → ℝ),
      (∀ z : T, inBox c w δ z.val ∧ 0 ≤ p z ∧ (0 < p z → z.val - 1 ∈ J)) ∧
      (∑ z, p z) = 1 ∧
      ∀ (A : Type) [CommRing A] [Fintype A] [DecidableEq A]
        (f : 𝓞 E →+* A), Function.Surjective f → IsCoprime J (RingHom.ker f) →
        spaced w (J * RingHom.ker f) →
        UniformTest p (fun z : T => f z.val) (1 / 100000000) := by
  obtain ⟨T,ht,h⟩ := residue_weights c w hw hd
  let r (z : 𝓞 E) := if z - 1 ∈ J then localWeight c w δ z else 0
  let p (z : T) := r z.val
  obtain ⟨b,hb,hmain⟩ := h J hj.1 hj.2
  have hp : 0 < ∑ z, p z := by
    have eq : ∑ z, p z = ∑ z ∈ T, r z := sum_attach T r
    rw [eq]
    have le := (abs_le.mp (hmain 1)).1
    have e : (1 / 24 : ℝ) ^ finrank ℚ E < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    unfold r
    linarith only [le, mul_lt_mul_of_pos_right e hb]
  refine ⟨T, normalized p, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨box,nonneg⟩ := ht z.val z.prop
    refine ⟨box, div_nonneg (ite_nonneg nonneg le_rfl) hp.le, ?_⟩
    intro hz
    by_contra he
    simp [normalized,p,r,he] at hz
  · unfold normalized
    rw [← sum_div, div_self hp.ne']
  intro A _ _ _ f hf hc space
  obtain ⟨B,hB,all⟩ := h _ space.1 space.2
  have test (a : A) : |mass p (fun z : T => f z.val) a - B| ≤ (1/24 : ℝ) ^ finrank ℚ E * B := by
    obtain ⟨x,hx⟩ := observation J f hf hc a
    have eq : mass p (fun z : T => f z.val) a =
        ∑ z ∈ T, if z - x ∈ J * RingHom.ker f then localWeight c w δ z else 0 := by
      rw [← sum_attach]
      unfold mass avg
      refine sum_congr rfl ?_
      intro z _
      rw [hx]
      by_cases e : z.val - 1 ∈ J <;> by_cases e' : f z.val = a <;> simp [p, r, e, e']
    rw [eq]
    exact all x
  exact (conditional_mass hn hB test).2.2

omit [IsTotallyReal E] in
theorem split_slot_tests {ι : Type*} {A : Type} [CommRing A] [Fintype A] [DecidableEq A]
    {T : Finset (𝓞 E)} {p : T → ℝ} {w : Place E → ℝ} {J : Ideal (𝓞 E)}
    (all : ∀ (B : Type) [CommRing B] [Fintype B] [DecidableEq B]
      (f : 𝓞 E →+* B), Function.Surjective f → IsCoprime J (RingHom.ker f) →
      spaced w (J * RingHom.ker f) →
      UniformTest p (fun z : T => f z.val) (1 / 100000000))
    (σ : ι → 𝓞 E →+* A) (surj : ∀ i, Function.Surjective (σ i))
    (cop : ∀ i, IsCoprime J (RingHom.ker (σ i)))
    (disjoint : Pairwise fun i j => IsCoprime (RingHom.ker (σ i)) (RingHom.ker (σ j)))
    (one : ∀ i, spaced w (J * RingHom.ker (σ i)))
    (two : ∀ i j, i ≠ j → spaced w (J * (RingHom.ker (σ i) * RingHom.ker (σ j)))) :
    (∀ i, UniformTest p (fun z : T => σ i z.val) (1 / 100000000)) ∧
    (∀ i j, i ≠ j → UniformTest p (fun z : T => (σ i z.val, σ j z.val)) (1 / 100000000)) := by
  refine ⟨fun i => all A _ (surj i) (cop i) (one i), ?_⟩
  intro i j hij
  obtain ⟨onto,eq⟩ := joint _ _ (surj i) (surj j) (disjoint hij)
  apply all (A × A) ((σ i).prod (σ j)) onto
  · rw [eq]
    exact (cop i).mul_right (cop j)
  · rw [eq]
    exact two i j hij

end EveryGenus37.Bounds
