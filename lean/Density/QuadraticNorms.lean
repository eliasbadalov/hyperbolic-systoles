import Density.ArithmeticCohomology
import Density.LocalDescent
import Mathlib.RingTheory.DedekindDomain.Factorization

noncomputable section
open NumberField Module IsDedekindDomain IntermediateField
open scoped NumberField nonZeroDivisors

namespace Density.Tower
open Descent

variable {k L : Type} [Field k] [Field L] [Algebra k L] [NumberField L]

def ord (Q : HeightOneSpectrum (𝓞 L)) (x : Lˣ) : ℤ :=
  FractionalIdeal.count L Q (FractionalIdeal.spanSingleton (𝓞 L)⁰ (x:L))

theorem ord_mul (Q : HeightOneSpectrum (𝓞 L)) (x y : Lˣ) :
    ord Q (x*y) = ord Q x + ord Q y := by
  unfold ord
  rw [Units.val_mul,map_mul]
  exact FractionalIdeal.count_mul L Q
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr y.ne_zero)

theorem ord_one (Q : HeightOneSpectrum (𝓞 L)) : ord Q 1 = 0 := by
  have he := ord_mul Q 1 1
  rw [one_mul] at he
  omega

theorem ord_sign (Q : HeightOneSpectrum (𝓞 L)) (b : GS.F₂) : ord Q (eps L b) = 0 := by
  have he := congrArg (ord Q) (eps_sq (L := L) b)
  rw [pow_two,ord_mul,ord_one] at he
  omega

/-- The norm criterion at a quadratic layer of a totally real unramified
tower. Both the base element and the prospective norm witness live in L.
The fixed-point conditions put them in k and L^H respectively. -/
def QuadraticNorms : Prop :=
  ∀ (k L : Type) [Field k] [Field L] [NumberField k] [NumberField L] [Algebra k L]
    [IsTotallyReal k] [IsTotallyReal L] [IsGalois k L],
    ∀ e : ℕ, finrank k L = 2^(e+1) → differentIdeal (𝓞 k) (𝓞 L) = ⊤ →
    ∀ H : Subgroup (L ≃ₐ[k] L), H.index = 2 →
    ∀ a : Lˣ, (∀ g : L ≃ₐ[k] L, g • a = a) →
    (∀ Q : HeightOneSpectrum (𝓞 L), ∀ g ∉ H, Preserves (ord Q) g → Even (ord Q a)) →
    ∃ x : Lˣ, (∀ g ∈ H, g • x = x) ∧ (∀ g ∉ H, g • x * x = a)

omit [NumberField L] in
theorem sign_cycle {α : (L ≃ₐ[k] L) → (L ≃ₐ[k] L) → GS.F₂} (hf : GS.Cocycle α) :
    Cycle (fun g h => eps L (α g h)) := by
  intro g h i
  rw [eps_smul,← eps_add,← eps_add,hf]

omit [NumberField L] in
theorem subgroup_H90 [FiniteDimensional k L] (H : Subgroup (L ≃ₐ[k] L)) : H90 H Lˣ := by
  intro z hz
  let e := subgroupEquivAlgEquiv H
  let b := fun g => z (e.symm g).val
  have hb : groupCohomology.IsMulCocycle₁ b := by
    intro g h
    change z (e.symm (g*h)).val = g • z (e.symm h).val * z (e.symm g).val
    rw [map_mul]
    exact hz _ (e.symm g).prop _ (e.symm h).prop
  obtain ⟨x,hx⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units b hb
  refine ⟨x,fun g hg => ?_⟩
  have he := hx (e ⟨g,hg⟩)
  unfold b at he
  rw [e.symm_apply_apply] at he
  exact he

omit [NumberField L] in
theorem subgroup_signs [FiniteDimensional k L] (H : Subgroup (L ≃ₐ[k] L))
    (hs : SignSplitting (fixedField H) L)
    {α : (L ≃ₐ[k] L) → (L ≃ₐ[k] L) → GS.F₂} (hf : GS.Cocycle α) :
    ∃ c : (L ≃ₐ[k] L) → Lˣ, ∀ g ∈ H, ∀ h ∈ H, eps L (α g h) = cob c g h := by
  classical
  let e := subgroupEquivAlgEquiv H
  let β := fun g h => α (e.symm g).val (e.symm h).val
  have hb : GS.Cocycle β := by
    intro g h i
    unfold β
    rw [map_mul,map_mul]
    exact hf _ _ _
  obtain ⟨b,hb'⟩ := hs β hb
  let c := fun g => if h : g ∈ H then b (e ⟨g,h⟩) else 1
  refine ⟨c,fun g hg h hh => ?_⟩
  have ht := hb' (e ⟨g,hg⟩) (e ⟨h,hh⟩)
  unfold β at ht
  rw [e.symm_apply_apply,e.symm_apply_apply,← map_mul] at ht
  simp only [cob,c,dite_eq_left hg,dite_eq_left hh,dite_eq_left (H.mul_mem hg hh)]
  exact eq_div_iff_mul_eq'.mpr ht.symm

variable [NumberField k]

theorem different_subfield (M : IntermediateField k L) (hu : differentIdeal (𝓞 k) (𝓞 L) = ⊤) :
    differentIdeal (𝓞 M) (𝓞 L) = ⊤ := by
  let _ : Algebra (FractionRing (𝓞 k)) (FractionRing (𝓞 M)) := FractionRing.liftAlgebra _ _
  let _ : Algebra (FractionRing (𝓞 k)) (FractionRing (𝓞 L)) := FractionRing.liftAlgebra _ _
  let _ : Algebra (FractionRing (𝓞 M)) (FractionRing (𝓞 L)) := FractionRing.liftAlgebra _ _
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 k) (𝓞 M) (𝓞 L)] at hu
  exact top_unique (hu.ge.trans Ideal.mul_le_left)

theorem signs_of_norms (hn : QuadraticNorms) : UnramifiedSigns := by
  intro k L kf lf kn ln la kt lt lg e
  induction e generalizing k with
  | zero =>
    intro he hu α _
    have hc := IsGalois.card_aut_eq_finrank k L
    rw [he,pow_zero] at hc
    let : Subsingleton (L ≃ₐ[k] L) := (Nat.card_eq_one_iff_unique.mp hc).1
    refine ⟨fun _ => eps L (α 1 1),fun g h => ?_⟩
    rw [eps_smul,Subsingleton.elim g 1,Subsingleton.elim h 1]
  | succ e ih =>
    intro he hu α hα
    have hc := (IsGalois.card_aut_eq_finrank k L).trans he
    obtain ⟨H,hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := L ≃ₐ[k] L) 2
      (show 2^e ∣ Nat.card (L ≃ₐ[k] L) by rw [hc]; exact pow_dvd_pow _ (Nat.le_succ _))
    have hi : H.index = 2 := by
      have ht := H.card_mul_index
      rw [hH,hc,pow_succ] at ht
      exact Nat.eq_of_mul_eq_mul_left (by positivity) ht
    let : IsTotallyReal (fixedField H) := IsTotallyReal.of_algebra (fixedField H) L
    have hs := ih (fixedField H) ((finrank_fixedField_eq_card H).trans hH)
      (different_subfield (fixedField H) hu)
    let f := fun g h => eps L (α g h)
    obtain ⟨c,a,ha⟩ := descend hi (sign_cycle hα) (subgroup_H90 H) (subgroup_signs H hs hα)
    have hv (Q : HeightOneSpectrum (𝓞 L)) (g : L ≃ₐ[k] L) (hg : g ∉ H)
        (hp : Preserves (ord Q) g) : Even (ord Q a) := by
      have hl : LocallySplit (ord Q) f :=
        ⟨fun _ => 0,fun i j _ _ => by simp [f,ord_sign]⟩
      exact even_of_inflated hi ha (hl.adjusted (ord_mul Q) c) (ord_one Q) hg hp
    obtain ⟨x,hx,hxa⟩ := hn k L e he hu H hi a ha.fixed hv
    obtain ⟨b,hb⟩ := split_of_norm hi ha x hx hxa
    exact ⟨b,fun g h => (eq_div_iff_mul_eq'.mp (hb g h)).symm⟩

end Density.Tower
