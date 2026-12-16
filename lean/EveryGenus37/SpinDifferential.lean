import EveryGenus37.SpinLocal
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Topology.Connected.TotallyDisconnected

open Set Filter Topology
open scoped ComplexConjugate UpperHalfPlane
noncomputable section
namespace EveryGenus37.Spin

theorem conformal_of_speed (T : ℂ →L[ℝ] ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ v, a * ‖T v‖ = b * ‖v‖) : IsConformalMap T := by
  let u : ℂ →ₗᵢ[ℝ] ℂ := {
    toLinearMap := (a/b) • T.toLinearMap
    norm_map' := by
      intro x
      change ‖(a/b) • T x‖ = ‖x‖
      rw [norm_smul, Real.norm_of_nonneg (div_pos ha hb).le, div_mul_eq_mul_div, h,
        mul_comm b, mul_div_cancel_right₀ _ hb.ne'] }
  refine ⟨(a/b)⁻¹,inv_ne_zero (div_pos ha hb).ne',u,?_⟩
  ext1 x
  change T x = (a/b)⁻¹ • (a/b) • T x
  rw [inv_smul_smul₀ (div_pos ha hb).ne']

theorem alternatives {T : ℂ →L[ℝ] ℂ} (ht : IsConformalMap T) :
    (∀ v : ℂ, T v = v * T 1) ∨ (∀ v : ℂ, T v = conj v * T 1) := by
  rcases ht.is_complex_or_conj_linear with ⟨D,rfl⟩ | ⟨D,hD⟩
  · left
    intro v
    change D v = v * D 1
    simpa using (D.map_smul v (1:ℂ))
  · right
    intro v
    have h : D (conj v) = conj v * D 1 := by simpa using D.map_smul (conj v) (1:ℂ)
    have he (w : ℂ) : D w = T (conj w) := DFunLike.congr_fun hD w
    simpa only [he,starRingEnd_self_apply,map_one] using h

variable {M ι : Type} {F : ℍ → M}

/-- Local conformality and the transition law for actual derivatives
of the projected chart readings, with a choice of transition square roots. -/
structure Differential (F : ℍ → M) (ι : Type) where
  region : ι → Set M
  read : ι → M → ℂ
  op : ∀ i, IsOpen (F ⁻¹' region i)
  cover : ∀ z, ∃ i, F z ∈ region i
  T : ι → ℍ → ℂ →L[ℝ] ℂ
  cont : ∀ i, ContinuousOn (T i) (F ⁻¹' region i)
  deriv : ∀ i z, F z ∈ region i →
    HasFDerivAt (fun x : ℂ => read i (F (UpperHalfPlane.ofComplex x))) (T i z) (z:ℂ)
  conformal : ∀ i z, F z ∈ region i → IsConformalMap (T i z)
  c : ι → ι → M → ℂ
  change : ∀ i j, ContinuousOn (c i j ∘ F) ((F ⁻¹' region i) ∩ (F ⁻¹' region j))
  compat : ∀ i j z, F z ∈ region i → F z ∈ region j →
    ∀ v, c i j (F z) ^ 2 * T i z v = T j z v
  cocycle : ∀ i j k z, F z ∈ region i → F z ∈ region j → F z ∈ region k →
    c j k (F z) * c i j (F z) = c i k (F z)

namespace Differential
variable (P : Differential F ι)

theorem nz {i z} (h : F z ∈ P.region i) : P.T i z 1 ≠ 0 :=
  fun he => one_ne_zero ((P.conformal _ _ h).injective (he.trans (map_zero _).symm))

def data : Squares ℍ ι where
  U := fun i => F ⁻¹' P.region i
  op := P.op
  cover := P.cover
  d := fun i z => P.T i z 1
  nz := fun _ _ h => P.nz h
  cont := fun i => (P.cont i).clm_apply continuousOn_const
  c := fun i j => P.c i j ∘ F
  change := P.change
  square := fun i j z hi hj => P.compat i j z hi hj 1
  cocycle := P.cocycle

def sense (i : ι) (z : ℍ) : ℂ := P.T i z Complex.I / (Complex.I * P.T i z 1)

theorem sense_sq {i z} (h : F z ∈ P.region i) : P.sense i z ^ 2 = 1 := by
  have hn := mul_ne_zero Complex.I_ne_zero (P.nz h)
  rcases alternatives (P.conformal _ _ h) with ht | ht
  · rw [sense,ht Complex.I,div_self hn,one_pow]
  · rw [sense,ht Complex.I,Complex.conj_I,neg_mul,neg_div,div_self hn,neg_sq,one_pow]

theorem sense_eq {i j z} (hi : F z ∈ P.region i) (hj : F z ∈ P.region j) :
    P.sense i z = P.sense j z := by
  apply (div_eq_div_iff (mul_ne_zero Complex.I_ne_zero (P.nz hi))
    (mul_ne_zero Complex.I_ne_zero (P.nz hj))).mpr
  rw [← P.compat i j z hi hj 1,← P.compat i j z hi hj Complex.I]
  ring

theorem sense_constant : (∀ i z, F z ∈ P.region i → P.sense i z = 1) ∨
    (∀ i z, F z ∈ P.region i → P.sense i z = -1) := by
  let q (z : ℍ) : Signs := ⟨P.sense (P.data.idx z) z,P.sense_sq (P.data.mem z)⟩
  have hq (i z) (h : F z ∈ P.region i) : (q z).val = P.sense i z :=
    P.sense_eq (P.data.mem z) h
  have hc : Continuous q := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    apply continuous_iff_continuousAt.mpr
    intro z
    let i := P.data.idx z
    have hz : F z ∈ P.region i := P.data.mem z
    have ho : F ⁻¹' P.region i ∈ 𝓝 z := (P.op i).mem_nhds hz
    have ht := (P.cont i).continuousAt ho
    have hr : ContinuousAt (P.sense i) z :=
      (ht.clm_apply continuousAt_const).div
        (continuousAt_const.mul (ht.clm_apply continuousAt_const)) (mul_ne_zero Complex.I_ne_zero (P.nz hz))
    apply hr.congr_of_eventuallyEq
    filter_upwards [ho] with y hy using hq i y hy
  let : Finite Signs := signs_finite
  have he (i z) (h : F z ∈ P.region i) : P.sense i z = (q UpperHalfPlane.I).val := by
    rw [← hq i z h]
    exact congrArg Subtype.val ((isPreconnected_range hc).subsingleton
      (mem_range_self z) (mem_range_self UpperHalfPlane.I))
  rcases sq_eq_one_iff.mp (q UpperHalfPlane.I).property with h | h
  · exact Or.inl fun i z hz => (he _ _ hz).trans h
  · exact Or.inr fun i z hz => (he _ _ hz).trans h

theorem orientation : ∃ σ : ℂ ≃+* ℂ, Continuous σ ∧
    ∀ i z, F z ∈ P.region i → ∀ v, P.T i z v = σ v * P.T i z 1 := by
  rcases P.sense_constant with h | h
  · refine ⟨RingEquiv.refl _,continuous_id,fun i z hz => ?_⟩
    rcases alternatives (P.conformal _ _ hz) with ht | ht
    · exact ht
    have he := h _ _ hz
    rw [sense,ht Complex.I,Complex.conj_I,neg_mul,neg_div,
      div_self (mul_ne_zero Complex.I_ne_zero (P.nz hz))] at he
    norm_num at he
  · refine ⟨starRingAut,Complex.continuous_conj,fun i z hz => ?_⟩
    rcases alternatives (P.conformal _ _ hz) with ht | ht
    · have he := h _ _ hz
      rw [sense,ht Complex.I,div_self (mul_ne_zero Complex.I_ne_zero (P.nz hz))] at he
      norm_num at he
    exact ht

end Differential
end EveryGenus37.Spin
