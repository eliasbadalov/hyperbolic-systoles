import EveryGenus37.BaseSurface
import EveryGenus37.SignCover
import EveryGenus37.TraceQuatIndex

open Density Density.Quat NumberField Module Transfer
open scoped NumberField MatrixGroups UpperHalfPlane
namespace EveryGenus37
open Trace

variable {K : Type} [Field K] [NumberField K] [IsTotallyReal K] {r : ℕ}

/-- A marked base with a faithful coordinate homomorphism to the
norm-one group. This single base is common to all deletion profiles. -/
theorem explicit_base (σ : K →+* ℂ) (he : Even (finrank ℚ K)) (hn : 2 ≤ finrank ℚ K)
    (hd : (discr K).natAbs ≤ 2^(r*finrank ℚ K)) :
    ∃ (b : 𝓞 K) (s : Signature σ (-1) b) (B : ℕ) (X : Surface (B+1))
      (f : X.Γ →* Ones (-1) b), Function.Injective f ∧
      (∀ γ, s.action (f γ) = γ.val) ∧ 0 < B ∧
      B ≤ 2^((orderBits r + 20)*finrank ℚ K) ∧ Area X ∧ b ≠ 0 ∧
      ((Ideal.span {b}).absNorm:ℝ) ≤ 2^(finrank ℚ K) * Real.sqrt (discr K).natAbs := by
  obtain ⟨b,s,hb⟩ := parameter σ hn
  obtain ⟨W,hW,ho⟩ := compact_cover s
  let o := s.group W hW ho
  let e : o.units ≃* Ones (-1) b := (identify (-1) b).symm
  let H := (Congruence.principal (-1) b 3).comap e.toMonoidHom
  have ar : OrderArea r o := order_area he hd s hb W hW ho
  obtain ⟨B,X,hB,cap,ha,hX⟩ := order_base o ar e (fun _ => rfl)
  let g : X.Γ ≃* H := (MulEquiv.subgroupCongr hX).trans
    (H.equivMapOfInjective o.split o.injective).symm
  let f := e.toMonoidHom.comp (H.subtype.comp g.toMonoidHom)
  refine ⟨b,s,B,X,f,e.injective.comp (H.subtype_injective.comp g.injective),?_,
    hB,cap,ha,fun h => s.split.ne' (by rw [h,map_zero]),hb⟩
  intro γ
  change o.split (g γ).val = γ.val
  have hg := (H.equivMapOfInjective o.split o.injective).apply_symm_apply
    (MulEquiv.subgroupCongr hX γ)
  exact congrArg (fun y : H.map o.split => y.val) hg

omit [IsTotallyReal K] [NumberField K] in
theorem order_donor {ι J : Type} [Fintype ι] [Fintype J]
    {B : ℕ} {L : ℝ} (hB : 0 < B) (hL : 0 < L)
    (X : Surface (B+1)) (b : 𝓞 K) (f : X.Γ →* Ones (-1) b)
    (I : ι → Ideal (𝓞 K)) [∀ i, Finite (localOnes I b i)] (label : ι → Option J)
    (hlabel : ∀ j, ∃ i, label i = some j ∧ (2 : 𝓞 K) ∉ I i)
    (gap : ∀ x : X.Γ, f x ∈ orderLevel I b label → x ≠ 1 → ∀ z : ℍ, L ≤ dist z (x • z)) :
    ∃ d : ℕ, 0 < d ∧ 2 ^ Fintype.card J * d = (∏ i, Nat.card (localOnes I b i)) ∧
      ∃ Y : Surface (d*B+1), L ≤ sys Y := by
  have hh (j) : ∃ i, label i = some j ∧ (-1 : localOnes I b i) ≠ 1 := by
    obtain ⟨i,hi,h2⟩ := hlabel j
    exact ⟨i,hi,local_minus_ne_one I b i h2⟩
  exact ⟨_,signed_cover (localOnes I b) label hB hL X ((simultaneous I b).comp f) hh gap⟩

end EveryGenus37
