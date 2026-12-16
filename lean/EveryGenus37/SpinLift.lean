import EveryGenus37.SpinCharacter
import EveryGenus37.MetricSewing
import Transfer.Sew.HalfPlaneSpinLift

/-! A geometric lift of the projective action. A matrix belongs to the
lift precisely when its actual denominator transports the square roots
of the chart derivatives. The conjugate convention is allowed if the
initial developing isometry reverses the complex orientation. -/
open SystolicGrowth.Sewn Set Topology
open scoped UpperHalfPlane MatrixGroups
noncomputable section
namespace EveryGenus37.Spin

variable {M ι : Type} [TopologicalSpace M] {F : ℍ → M}

def Deck (F : ℍ → M) (A : SL(2,ℝ)) : Prop := ∀ z : ℍ, F (A • z) = F z

theorem neg_act (A : SL(2,ℝ)) (x : ℍ) : (-A) • x = A • x :=
  congrArg HalfPlaneSpinFrame.point (halfPlaneSpinFrame_neg_smul A ⟨x,1⟩)

theorem deck_lift (cov : IsCoveringMap F)
    (transitive : ∀ x y, F x = F y → ∃ A : SL(2,ℝ), Deck F A ∧ A • x = y)
    (P : Squares ℍ ι) (σ : ℂ ≃+* ℂ) (hσ : Continuous σ)
    (hu : ∀ A, Deck F A → ∀ i, MapsTo (fun x : ℍ => A • x) (P.U i) (P.U i))
    (hc : ∀ A, Deck F A → ∀ i j x, x ∈ P.U i → x ∈ P.U j → P.c i j (A • x) = P.c i j x)
    (hd : ∀ A, Deck F A → ∀ i x, x ∈ P.U i →
      P.d i (A • x) = σ (halfPlaneSpinDenominator A x) ^ 2 * P.d i x) :
    LiftedDeck F := by
  obtain ⟨s,hs,hsq,he⟩ := P.roots
  have sn (i x) (h : x ∈ P.U i) : s i x ≠ 0 := by
    intro h0
    apply P.nz _ _ h
    rw [← hsq _ _ h,h0]
    simp
  let ok (A : SL(2,ℝ)) := Deck F A ∧ ∀ i x, x ∈ P.U i →
    s i (A • x) = σ (halfPlaneSpinDenominator A x) * s i x
  have hmul {A B} (hA : ok A) (hB : ok B) : ok (A*B) := by
    refine ⟨fun z => by rw [mul_smul,hA.1,hB.1],fun i x hx => ?_⟩
    rw [mul_smul,hA.2 _ _ (hu B hB.1 _ hx),hB.2 i x hx,
      halfPlaneSpinDenominator_mul,map_mul,mul_assoc]
  have hinv {A} (hA : ok A) : ok A⁻¹ := by
    have hi : Deck F A⁻¹ := fun z => by simpa using (hA.1 (A⁻¹ • z)).symm
    refine ⟨hi,fun i x hx => ?_⟩
    have h := hA.2 i (A⁻¹ • x) (hu _ hi _ hx)
    rw [smul_inv_smul] at h
    rw [h,← mul_assoc,← map_mul,mul_comm (halfPlaneSpinDenominator A⁻¹ x),
      ← halfPlaneSpinDenominator_mul,mul_inv_cancel,halfPlaneSpinDenominator_one,map_one,one_mul]
  let Γ : Subgroup SL(2,ℝ) := {
    carrier := {A | ok A}
    one_mem' := ⟨fun z => by simp,fun i x _ => by simp⟩
    mul_mem' := hmul
    inv_mem' := hinv }
  refine ⟨Γ,fun γ => (show ok γ.val from γ.property).1,?_,?_⟩
  · intro x y hxy
    obtain ⟨A,hA,hy⟩ := transitive x y hxy
    let d (z : ℍ) := σ (halfPlaneSpinDenominator A z)
    have dc : Continuous d := hσ.comp (by unfold halfPlaneSpinDenominator; fun_prop)
    have dn (z) : d z ≠ 0 := (map_ne_zero σ).mpr (halfPlaneSpinDenominator_ne_zero _ _)
    have hcomp (i j z) (hi : z ∈ P.U i) (hj : z ∈ P.U j) :
        s i (A • z) * (d z * s j z) = s j (A • z) * (d z * s i z) := by
      rw [← he i j _ (hu A hA _ hi) (hu A hA _ hj),hc A hA _ _ _ hi hj,← he _ _ _ hi hj]
      ring
    have hd' (i z) (hi : z ∈ P.U i) :
        s i (A • z) ^ 2 = (d z * s i z)^2 := by
      rw [hsq _ _ (hu A hA _ hi),hd A hA _ _ hi,mul_pow,hsq _ _ hi]
    rcases P.unique_sign (s := fun i z => s i (A • z)) (t := fun i z => d z * s i z)
        (fun i => (hs i).comp (continuous_const_smul A).continuousOn (hu A hA i))
        (fun i => dc.continuousOn.mul (hs i)) hd'
        (fun i z hz => mul_ne_zero (dn z) (sn _ _ hz)) hcomp with h | h
    · exact ⟨⟨A,hA,h⟩,hy⟩
    · have hn : ok (-A) := by
        refine ⟨fun z => by rw [neg_act,hA z],fun i z hz => ?_⟩
        rw [neg_act,h _ _ hz,halfPlaneSpinDenominator_neg,map_neg,neg_mul]
      exact ⟨⟨-A,hn⟩,(neg_act A x).trans hy⟩
  · intro γ x hx
    have hγ : ok γ.val := γ.property
    have hfix : (fun z : ℍ => γ.val • z) = id :=
      cov.eq_of_comp_eq (continuous_const_smul γ.val) continuous_id (funext hγ.1) x hx
    apply Subtype.ext
    change γ.val = 1
    rcases (SystolicGrowth.Vendored.RiemannDynamics.smul_id_iff_pm_one γ.val).mp (congrFun hfix) with h | h
    · exact Subtype.ext (by simpa using h)
    · have hneg : γ.val = (-1 : SL(2,ℝ)) := Subtype.ext (by simpa using h)
      have hroot := hγ.2 _ _ (P.mem x)
      rw [show γ.val • x = x from hx,hneg,halfPlaneSpinDenominator_neg,
        halfPlaneSpinDenominator_one,map_neg,map_one,neg_one_mul] at hroot
      rw [eq_neg_iff_add_eq_zero,← two_mul] at hroot
      exact (sn _ _ (P.mem x) ((mul_eq_zero.mp hroot).resolve_left (by norm_num))).elim

end EveryGenus37.Spin
