import Density.OrbitWeight
import Density.Tilt

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]

def Major (p : OrbitWeight K) : Prop :=
  ∀ t : 𝓞 K, ∃ m : 𝓞 K → ℝ, Summable m ∧ (∀ x, 0 ≤ m x) ∧
    ∀ (s : ℝ), 1 < s → s ≤ 2 → ∀ x, p.value s x - p.value s (x+t) ≤ m x

def MajorInput : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K],
    ∃ p : OrbitWeight K, Major p

theorem translate_inj (J : Id K) (t : 𝓞 K) :
    Function.Injective (fun x : J.val => x.val+t) :=
  fun _ _ h => Subtype.ext (add_right_cancel h)

theorem translate_estimate {p : OrbitWeight K} (hp : Major p) (J : Id K) (t : 𝓞 K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 < s → s ≤ 2 →
      |wt s J * partZ (ClassGroup.mk0 J)⁻¹ s - ∑' x : J.val, p.value s (x.val+t)| ≤ C := by
  obtain ⟨m,hm,hm',ha⟩ := hp t
  obtain ⟨n,hn,hn',hb⟩ := hp (-t)
  let d := fun x : J.val => m x.val + n (x.val+t)
  have hd : Summable d := (hm.subtype _).add (hn.comp_injective (translate_inj J t))
  refine ⟨∑' x, d x,tsum_nonneg (fun _ => add_nonneg (hm' _) (hn' _)),?_⟩
  intro s hs hs'
  have hx := p.ideal_sum hs J
  have hy : Summable (fun x : J.val => p.value s (x.val+t)) :=
    (p.total hs).summable.comp_injective (translate_inj J t)
  rw [← hx.tsum_eq,← hx.summable.tsum_sub hy,← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm (hx.summable.sub hy).norm).trans
  apply (hx.summable.sub hy).norm.tsum_le_tsum _ hd
  intro x
  rw [Real.norm_eq_abs,abs_le]
  have h := hb s hs hs' (x.val+t)
  rw [add_neg_cancel_right] at h
  unfold d
  constructor <;> linarith [hm' x.val,hn' (x.val+t),ha s hs hs' x.val]

theorem residue_sum {p : OrbitWeight K} (hp : Major p) (J : Id K) (b : 𝓞 K ⧸ J.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 < s → s ≤ 2 →
      |wt s J * partZ (ClassGroup.mk0 J)⁻¹ s -
        ∑' x : (Ideal.Quotient.mk J.val) ⁻¹' {b}, p.value s x.val| ≤ C := by
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective b
  let e : J.val ≃ (Ideal.Quotient.mk J.val) ⁻¹' {Ideal.Quotient.mk J.val t} := {
    toFun x := ⟨x.val+t,Ideal.Quotient.eq.mpr (by rw [add_sub_cancel_right]; exact x.prop)⟩
    invFun x := ⟨x.val-t,Ideal.Quotient.eq.mp x.prop⟩
    left_inv _ := Subtype.ext (add_sub_cancel_right _ _)
    right_inv _ := Subtype.ext (sub_add_cancel _ _) }
  obtain ⟨C,hC,h⟩ := translate_estimate hp J t
  refine ⟨C,hC,fun s hs hs' => ?_⟩
  rw [← e.tsum_eq]
  exact h s hs hs'

end Density.Norms
