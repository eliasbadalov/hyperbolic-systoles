import Density.PartialZ

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]

abbrev partners (J : Id K) := InClass (ClassGroup.mk0 J)⁻¹
abbrev inside (J : Id K) := {x : J.val // x.val ≠ 0}

theorem principal_partner (J : Id K) (I : partners J) :
    ∃ a : 𝓞 K, J.val * I.val.val = Ideal.span {a} := by
  have hc : ClassGroup.mk0 (J * I.val) = 1 := by rw [map_mul,I.prop,mul_inv_cancel]
  exact ((ClassGroup.mk0_eq_one_iff (J * I.val).prop).mp hc).principal

def gen (J : Id K) (I : partners J) := (principal_partner J I).choose

theorem gen_span (J : Id K) (I : partners J) :
    J.val * I.val.val = Ideal.span {gen J I} := (principal_partner J I).choose_spec

theorem gen_ne (J : Id K) (I : partners J) : gen J I ≠ 0 := by
  intro h
  exact mul_ne_zero (id_ne J) (id_ne I.val) ((gen_span J I).trans
    (Ideal.span_singleton_eq_bot.mpr h))

omit [NumberField K] in
theorem span_unit (a : 𝓞 K) (u : (𝓞 K)ˣ) : Ideal.span {a*u.val} = Ideal.span {a} :=
  Ideal.span_singleton_eq_span_singleton.mpr (Associated.symm ⟨u,rfl⟩)

def elem (J : Id K) (p : partners J × (𝓞 K)ˣ) : inside J :=
  ⟨⟨gen J p.1 * p.2.val, by
    have h : Ideal.span {gen J p.1 * p.2.val} ≤ J.val := by
      rw [span_unit,← gen_span]; exact Ideal.mul_le_left
    exact h (Ideal.subset_span (Set.mem_singleton _))⟩,mul_ne_zero (gen_ne J p.1) p.2.ne_zero⟩

theorem span_elem (J : Id K) (p : partners J × (𝓞 K)ˣ) :
    Ideal.span {(elem J p).val.val} = J.val * p.1.val.val :=
  (span_unit _ p.2).trans (gen_span J p.1).symm

theorem elem_bij (J : Id K) : Function.Bijective (elem J) := by
  constructor
  · rintro ⟨I,u⟩ ⟨I',v⟩ he
    have ht := congrArg (fun x : inside J => Ideal.span {x.val.val}) he
    change Ideal.span {(elem J (I,u)).val.val} = Ideal.span {(elem J (I',v)).val.val} at ht
    rw [span_elem,span_elem] at ht
    have hi : I = I' := Subtype.ext (Subtype.ext (mul_left_cancel₀ (id_ne J) ht))
    subst I'
    exact Prod.ext rfl (Units.ext (mul_left_cancel₀ (gen_ne J I)
      (congrArg (fun x : inside J => x.val.val) he)))
  intro x
  have hx : Ideal.span {x.val.val} ≤ J.val := by rw [Ideal.span_le,Set.singleton_subset_iff]; exact x.val.prop
  obtain ⟨I,hi⟩ := Ideal.dvd_iff_le.mpr hx
  have hn : I ≠ 0 := by
    intro h
    exact x.prop (Ideal.span_singleton_eq_bot.mp (by rw [hi,h,mul_zero]; rfl))
  let A : Id K := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩
  have hc : ClassGroup.mk0 (J*A) = 1 :=
    (ClassGroup.mk0_eq_one_iff (J*A).prop).mpr ⟨⟨x.val.val,hi.symm⟩⟩
  rw [map_mul] at hc
  let B : partners J := ⟨A,eq_inv_of_mul_eq_one_right hc⟩
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp ((gen_span J B).symm.trans hi.symm)
  exact ⟨(B,u),Subtype.ext (Subtype.ext hu)⟩

end Density.Norms
