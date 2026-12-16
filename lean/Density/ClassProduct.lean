import Density.Represent
import Density.SmallTower

open NumberField
open scoped NumberField nonZeroDivisors
namespace Density.Tower

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

omit [NumberField L] in
theorem class_product {a b : 𝓞 L} (ha : a ≠ 0) (hb : b ≠ 0)
    {I J : (Ideal (𝓞 k))⁰} {A B : Ideal (𝓞 L)}
    (hi : Ideal.span {a} = A^2 * I.val.map (algebraMap (𝓞 k) (𝓞 L)))
    (hj : Ideal.span {b} = B^2 * J.val.map (algebraMap (𝓞 k) (𝓞 L)))
    (hc : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ∃ w : 𝓞 L, w ≠ 0 ∧ Represents k ((a:L)*b) (w:L) ∧ IsSquare (Ideal.span {w}) := by
  obtain ⟨s,t,hs,ht,hst⟩ := ClassGroup.mk0_eq_mk0_iff.mp hc
  let f := algebraMap (𝓞 k) (𝓞 L)
  let D := Ideal.span {s} * I.val
  have hm : f (s*t) ≠ 0 := by
    intro hz
    exact mul_ne_zero hs ht ((FaithfulSMul.algebraMap_injective (𝓞 k) (𝓞 L))
      (hz.trans (map_zero f).symm))
  refine ⟨a*b*f (s*t),mul_ne_zero (mul_ne_zero ha hb) hm,⟨(↑(s*t : 𝓞 k):k),1,?_⟩,?_⟩
  · rw [one_pow,mul_one]; rfl
  have hd : D*D = I.val*J.val*Ideal.span {s*t} := by
    unfold D
    rw [← Ideal.span_singleton_mul_span_singleton]
    conv_lhs => rhs; rw [hst]
    ac_rfl
  have hmap : Ideal.span {f (s*t)} = (Ideal.span {s*t}).map f := by
    rw [Ideal.map_span,Set.image_singleton]
  refine ⟨A*B*D.map f,?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,
    hi,hj,hmap,← pow_two,mul_pow,mul_pow,pow_two (D.map f),← Ideal.map_mul,hd,
    Ideal.map_mul,Ideal.map_mul]
  unfold f
  ac_rfl

omit [NumberField k] in
theorem reduce_pair {a : 𝓞 L} (ha : a ≠ 0) (h : IsSquare (Ideal.span {a}))
    {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) {u : L} (hu : Stable k u)
    (hr : Represents k u (a:L)) :
    ∃ z : 𝓞 L, Reduced k S z ∧ Represents k u (z:L) := by
  obtain ⟨b,z,_,hz,he,hi,hv⟩ := avoid_all ha h hp
  have hrep : Represents k (a:L) (z:L) := by
    refine ⟨1,(b:L)/a,?_⟩
    have hh : (b:L)^2 = (a:L)*z := by
      simpa only [map_pow,map_mul] using congrArg (algebraMap (𝓞 L) L) he
    have hn : (a:L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
    rw [map_one,div_pow,hh]
    field_simp
  exact ⟨z,⟨hz,(hr.trans hrep).stable hu,hi,hv⟩,hr.trans hrep⟩

theorem square_count : SquareCount := by
  classical
  intro k kf kn kt hk S hs L lf ln la lt lg hu _ hd hc A hA x hx hi
  cases isEmpty_or_nonempty A with
  | inl h => simp
  | inr h =>
    choose a ha hr using fun i => integer_rep k (x i)
    have hst (i) := (hr i).stable (hx i).stable
    choose I J hJ using fun i => base_support hu (ha i) (hst i)
    let c := fun i => ClassGroup.mk0 (I i)
    let r := Function.invFun c
    have hcr (i) : ClassGroup.mk0 (I i) = ClassGroup.mk0 (I (r (c i))) :=
      (Function.apply_invFun_apply (f := c) (a := i)).symm
    have hrep (i) : ∃ z : 𝓞 L, Reduced k S z ∧
        Represents k ((x i:L)*(x (r (c i)):L)) (z:L) := by
      obtain ⟨w,hw,hw',hsq⟩ := class_product (ha i) (ha (r (c i))) (hJ i)
        (hJ (r (c i))) (hcr i)
      exact reduce_pair hw hsq (fun p hp => (hs p hp).1)
        ((hx i).stable.mul (hx _).stable) (((hr i).mul (hr _)).trans hw')
    choose z hz hzr using hrep
    obtain ⟨f,hf⟩ := local_labels hk hs hd hc
    let code := fun i => (c i, f (z i))
    have hinj : Function.Injective code := by
      intro i j he
      have h1 : c i = c j := congrArg Prod.fst he
      have h2 : f (z i) = f (z j) := congrArg Prod.snd he
      have ht := hzr i
      rw [h1] at ht
      exact hi i j (rep_same (RingOfIntegers.coe_ne_zero_iff.mpr (hz i).nonzero)
        (RingOfIntegers.coe_ne_zero_iff.mpr (hz j).nonzero) ht (hzr j)
        (hf _ _ (hz i) (hz j) h2))
    obtain ⟨emb⟩ := Zeta.prime_slots k Nat.prime_two
    let : Finite (Zeta.fiber k 2) := Finite.of_injective emb emb.injective
    have hn := Nat.card_le_card_of_injective code hinj
    rw [Nat.card_prod] at hn
    exact hn.trans (Nat.mul_le_mul_left _ (labels_bound hk S))

theorem tower_of_norms_only (hn : QuadraticNorms) (k : Type) [Field k] [NumberField k]
    [IsTotallyReal k] (hk : Module.finrank ℚ k = 2) (hδ : (discr k).natAbs ≤ 2^(C*2))
    (S T : Finset ℕ) (hdis : Disjoint S T)
    (hp : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime)
    (hq : ∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ∣ (discr k).natAbs)
    (hs : S.card = U) (ht : 22000 ≤ T.card) (m : ℕ) :
    ∃ e, m ≤ e ∧ Small k S e :=
  small_tower hn square_count k hk hδ S T hdis hp hq hs ht m

end Density.Tower
