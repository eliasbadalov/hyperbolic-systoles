import Density.IndexArea
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

open MeasureTheory Matrix
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise
noncomputable section
namespace Density
attribute [local instance] slInvariant

variable {G : Type} [Group G] [Countable G] (f : G →* SL(2,ℝ)) (H : Subgroup G)
    [H.FiniteIndex] {A : Set ℍ}

def hits (f : G →* SL(2,ℝ)) (T : Set ℍ) (x : ℍ) : ℝ≥0∞ :=
  ∑' g : G, T.indicator (fun _ => (1:ℝ≥0∞)) (f g • x)

theorem hits_measurable {T : Set ℍ} (ht : MeasurableSet T) : Measurable (hits f T) :=
  Measurable.tsum fun g =>
    (measurable_const.indicator ht).comp (measurable_const_smul (f g))

theorem hits_integral (hi : Function.Injective f) (ha : IsFundamentalDomain (H.map f) A volume)
    (T : Set ℍ) (ht : MeasurableSet T) :
    ∫⁻ x in A, hits f T x = H.index * volume T := by
  let e := H.equivMapOfInjective f hi
  let : Countable (H.map f) := Function.Surjective.countable e.surjective
  let _ := Fintype.ofFinite (G ⧸ H)
  let v (g : G) (x : ℍ) := T.indicator (fun _ => (1:ℝ≥0∞)) (f g • x)
  have hv (g : G) : Measurable (v g) :=
    (measurable_const.indicator ht).comp (measurable_const_smul (f g))
  have hint (g : G) : ∫⁻ x in A, v g x = volume ((f g)⁻¹ • T ∩ A) := by
    have he : v g = ((f g)⁻¹ • T).indicator (fun _ => (1:ℝ≥0∞)) := by
      ext x
      have hx : x ∈ (f g)⁻¹ • T ↔ f g • x ∈ T := by
        constructor
        · rintro ⟨y,hy,rfl⟩
          simpa using hy
        · exact fun hx => ⟨_,hx,inv_smul_smul _ _⟩
      unfold v
      by_cases hh : f g • x ∈ T
      · rw [Set.indicator_of_mem hh,Set.indicator_of_mem (hx.mpr hh)]
      · rw [Set.indicator_of_notMem hh,Set.indicator_of_notMem (mt hx.mp hh)]
    rw [he,lintegral_indicator (ht.const_smul _),setLIntegral_one,
      Measure.restrict_apply (ht.const_smul _)]
  have hq (q : G ⧸ H) :
      ∑' h : H, volume ((f (q.out*h.val))⁻¹ • T ∩ A) = volume T := by
    let U := (f q.out)⁻¹ • T
    have he := ha.measure_eq_tsum U
    rw [← e.toEquiv.tsum_eq, ← (Equiv.inv H).tsum_eq] at he
    have hu : volume U = volume T := measure_smul volume _ _
    rw [← hu,he]
    refine tsum_congr fun h => ?_
    change volume ((f (q.out*h.val))⁻¹ • T ∩ A) =
      volume (f (h.val)⁻¹ • ((f q.out)⁻¹ • T) ∩ A)
    rw [map_mul,_root_.mul_inv_rev,map_inv,mul_smul]
  change ∫⁻ x in A, ∑' g, v g x = _
  rw [lintegral_tsum fun g => (hv g).aemeasurable]
  simp_rw [hint]
  rw [sum_cosets H]
  simp only [hq,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Subgroup.index,Nat.card_eq_fintype_card]

theorem weighted_area (hi : Function.Injective f) (ha : IsFundamentalDomain (H.map f) A volume)
    {ι : Type} [Fintype ι] (T : ι → Set ℍ) (ht : ∀ i, MeasurableSet (T i))
    (M : ℝ≥0∞) (h : ∀ x, M ≤ ∑ i, hits f (T i) x) :
    M * volume A ≤ H.index * ∑ i, volume (T i) := by
  have hv := lintegral_mono (μ := volume.restrict A) (fun x => h x)
  rw [setLIntegral_const, lintegral_finsetSum _ (fun i _ => hits_measurable f (ht i))]
    at hv
  have he (i : ι) := hits_integral f H hi ha _ (ht i)
  simpa only [he, Finset.mul_sum] using hv

omit [Countable G] in
theorem hits_lower {ι J : Type} [Fintype ι] [Fintype J] (T : ι → Set ℍ)
    (x : ℍ) (key : J → ι × G) (hi : Function.Injective key)
    (hk : ∀ j, f (key j).2 • x ∈ T (key j).1) :
    (Fintype.card J : ℝ≥0∞) ≤ ∑ i, hits f (T i) x := by
  let w (p : ι × G) := (T p.1).indicator (fun _ => (1:ℝ≥0∞)) (f p.2 • x)
  have he (j : J) : w (key j) = 1 := Set.indicator_of_mem (hk j) _
  have h := ENNReal.tsum_comp_le_tsum_of_injective hi w
  rw [tsum_fintype, ENNReal.tsum_prod',tsum_fintype] at h
  simpa only [he,Finset.sum_const, Finset.card_univ,nsmul_eq_mul,mul_one] using! h

end Density
