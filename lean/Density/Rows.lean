import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Fintype.EquivFin

open scoped Classical
noncomputable section
namespace Density

variable {G : Type*} [Group G] {H K : Subgroup G}

abbrev PairIndex (H K : Subgroup G) := (G ⧸ K) × H

structure Rows (H K : Subgroup G) where
  index : G ≃ Bool × PairIndex H K
  order : G → (Bool × H ≃ K)
  first : ∀ (g : G) (u : H), (order g (false,u)).val = u.val
  align : ∀ (g : G) (b : Bool) (u : H),
    index (g * (order g (b,u)).val) = (b ^^ (index g).1, (index g).2.1, (index g).2.2*u)

theorem bool_count : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]

theorem Rows.count (v : Rows H K) : 2 * Nat.card (PairIndex H K) = Nat.card G := by
  simpa only [Nat.card_prod, bool_count] using (Nat.card_congr v.index).symm

private lemma equiv_from_inj {α β : Type*} [Finite α] [Finite β] (f : α → β)
    (hi : Function.Injective f) (hc : Nat.card α = Nat.card β) : Function.Bijective f := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  exact (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,by simpa only [Nat.card_eq_fintype_card] using hc⟩

/-- One matching on the Galois group works at every translated coordinate.
Only the first component, a Boolean, distinguishes the two branches. -/
theorem rows_exist [Finite G] (hl : H ≤ K) (hc : Nat.card K = 2 * Nat.card H) :
    Nonempty (Rows H K) := by
  let T := H.subgroupOf K
  have ht : Nat.card (K ⧸ T) = 2 := by
    have h : Nat.card T = Nat.card H := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hl).toEquiv
    have h' := T.card_eq_card_quotient_mul_card_subgroup
    rw [h,hc] at h'
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h'.symm
  let _ := Fintype.ofFinite (K ⧸ T)
  let e : Bool ≃ (K ⧸ T) := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, bool_count, ht])
  let rep (b : Bool) := (e b).out
  let f (x : Bool × PairIndex H K) : G := x.2.1.out * ((rep x.1).val * x.2.2.val)
  have hf (x : Bool × PairIndex H K) : (QuotientGroup.mk (f x) : G ⧸ K) = x.2.1 :=
    (QuotientGroup.mk_mul_of_mem _ (K.mul_mem (rep _).prop (hl x.2.2.prop))).trans
      (QuotientGroup.out_eq' _)
  have fi : Function.Injective f := by
    rintro ⟨b,q,u⟩ ⟨c,t,v⟩ h
    have hq : q = t := (hf (b,q,u)).symm.trans
      ((congrArg (fun z : G => (QuotientGroup.mk z : G ⧸ K)) h).trans (hf (c,t,v)))
    subst t
    change q.out * ((rep b).val * u.val) = q.out * ((rep c).val * v.val) at h
    have he := mul_left_cancel h
    have hbc : b = c := by
      apply e.injective
      rw [← QuotientGroup.out_eq' (e b), ← QuotientGroup.out_eq' (e c), QuotientGroup.eq]
      change (rep b).val⁻¹ * (rep c).val ∈ H
      have h' : (rep b).val⁻¹ * (rep c).val = u.val * v.val⁻¹ := by
        apply eq_mul_inv_iff_mul_eq.mpr
        rw [mul_assoc, inv_mul_eq_iff_eq_mul]
        exact he.symm
      rw [h']
      exact H.mul_mem u.prop (H.inv_mem v.prop)
    subst c
    have hu : u = v := Subtype.ext (mul_left_cancel he)
    rw [hu]
  have fc : Nat.card (Bool × PairIndex H K) = Nat.card G := by
    rw [K.card_eq_card_quotient_mul_card_subgroup, hc, Nat.card_prod, bool_count,
      PairIndex, Nat.card_prod, mul_left_comm]
  let index := (Equiv.ofBijective f (equiv_from_inj f fi fc)).symm
  have hf' (x : Bool × PairIndex H K) : index (f x) = x := index.apply_symm_apply _
  have hg (g : G) : f (index g) = g := index.symm_apply_apply _
  let shift (g : G) (z : Bool × H) : Bool × PairIndex H K :=
    (z.1 ^^ (index g).1, (index g).2.1, (index g).2.2 * z.2)
  have hmem (g : G) (z : Bool × H) : g⁻¹ * f (shift g z) ∈ K := by
    rw [← QuotientGroup.eq, hf]
    exact (congrArg (fun z : G => (QuotientGroup.mk z : G ⧸ K)) (hg g)).symm.trans (hf (index g))
  let v (g : G) (z : Bool × H) : K := ⟨_, hmem g z⟩
  have vi (g : G) : Function.Injective (v g) := by
    intro x y h
    have he := fi (mul_left_cancel (congrArg Subtype.val h))
    have hb : (x.1 ^^ (index g).1) = (y.1 ^^ (index g).1) := congrArg Prod.fst he
    exact Prod.ext (by cases hx : (index g).1 <;> simpa [hx] using hb) (mul_left_cancel (congrArg (fun t => t.2.2) he))
  have vc : Nat.card (Bool × H) = Nat.card K := by rw [Nat.card_prod, bool_count, hc]
  refine ⟨⟨index,fun g => Equiv.ofBijective (v g) (equiv_from_inj _ (vi g) vc),?_,?_⟩⟩
  · intro g u
    change g⁻¹ * f (shift g (false,u)) = u.val
    rw [inv_mul_eq_iff_eq_mul]
    have hh : f (shift g (false,u)) = f (index g) * u.val := by
      simp [f, shift, mul_assoc]
    rw [hh, hg]
  · intro g b u
    change index (g * (g⁻¹ * f (shift g (b,u)))) = _
    rw [mul_inv_cancel_left, hf']

end Density
