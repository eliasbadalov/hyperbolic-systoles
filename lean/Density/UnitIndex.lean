import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

noncomputable section
namespace Density.Norms
open Subgroup

variable {U F V : Type} [CommGroup U] [CommGroup F] [CommGroup V]

/-- Compute the index of a subgroup by projection to a quotient
and restriction to its kernel. -/
theorem index_exact (B : Subgroup U) (i : F →* U) (p : U →* V)
    (hp : Function.Surjective p) (he : i.range = p.ker) :
    B.index = (B.comap i).index * (B.map p).index := by
  rw [index_comap,he,index_map,p.range_eq_top_of_surjective hp,index_top,mul_one,
    ← relIndex_sup_left]
  exact (relIndex_mul_index le_sup_left).symm

theorem index_image (B : Subgroup U) (p : U →* V) (h : B ⊓ p.ker = ⊥) :
    (B.map p).index * Nat.card p.ker = B.index * p.range.index := by
  have hi := relIndex_mul_index (show B ≤ B ⊔ p.ker from le_sup_left)
  rw [relIndex_sup_left,← inf_relIndex_right,h,relIndex_bot_left] at hi
  rw [index_map,← hi]
  ac_rfl

def sq (A : Type) [CommGroup A] : Subgroup A := (powMonoidHom 2 : A →* A).range

theorem mem_sq {x : U} : x ∈ sq U ↔ ∃ y : U, y^2 = x := Iff.rfl

structure UnitData (F U : Type) [CommGroup F] [CommGroup U] where
  j : F →* U
  n : U →* F
  s : U →* U
  inj : Function.Injective j
  fixed : ∀ x, s x = x ↔ ∃ y, j y = x
  norm : ∀ x, j (n x) = x * s x
  invol : ∀ x, s (s x) = x
  torsion : ∀ x, x^2 = 1 → s x = x
  signs : Nat.card (powMonoidHom 2 : F →* F).ker = 2

namespace UnitData
variable (d : UnitData F U)

theorem sj (a : F) : d.s (d.j a) = d.j a := (d.fixed _).mpr ⟨a,rfl⟩

theorem nj (a : F) : d.n (d.j a) = a^2 := by
  apply d.inj
  rw [d.norm,d.sj,map_pow,pow_two]

theorem ns (x : U) : d.n (d.s x) = d.n x := by
  apply d.inj
  rw [d.norm,d.norm,d.invol,mul_comm]

def delta : U →* d.n.ker where
  toFun x := ⟨x / d.s x,by rw [MonoidHom.mem_ker,map_div,d.ns,div_self']⟩
  map_one' := Subtype.ext (by change (1:U) / d.s 1 = 1; simp)
  map_mul' x y := Subtype.ext (by
    change x*y/d.s (x*y) = (x/d.s x)*(y/d.s y)
    rw [map_mul,div_mul_div_comm])

theorem delta_one (x : U) : d.delta x = 1 ↔ ∃ a, d.j a = x := by
  rw [← d.fixed,Subtype.ext_iff]
  change x / d.s x = 1 ↔ _
  rw [div_eq_one,eq_comm]

def pair : U →* F × d.n.ker := d.n.prod d.delta

def combine : F × d.n.ker →* U where
  toFun p := d.j p.1 * p.2.val
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul,Prod.snd_mul,Subgroup.coe_mul,map_mul]
    ac_rfl

theorem combine_pair (x : U) : d.combine (d.pair x) = x^2 := by
  change d.j (d.n x) * (x / d.s x) = _
  rw [d.norm,pow_two,mul_assoc,mul_div_cancel]

theorem pair_index : d.pair.range.index = (sq F).index * d.delta.range.index := by
  let i := MonoidHom.inl F d.n.ker
  let p := MonoidHom.snd F d.n.ker
  have he : i.range = p.ker := by
    ext z
    change (∃ a : F, (a, (1:d.n.ker)) = z) ↔ z.2 = 1
    obtain ⟨z,w⟩ := z
    simp [eq_comm]
  have hc : d.pair.range.comap i = sq F := by
    ext z
    change (∃ x, (d.n x,d.delta x) = (z,1)) ↔ ∃ a, a^2 = z
    simp only [Prod.mk.injEq,delta_one]
    constructor
    · rintro ⟨x,hx,a,rfl⟩
      exact ⟨a,(d.nj a).symm.trans hx⟩
    · rintro ⟨a,rfl⟩
      exact ⟨d.j a,d.nj a,a,rfl⟩
  have hm : d.pair.range.map p = d.delta.range := by
    rw [← MonoidHom.range_comp]
    rfl
  rw [index_exact d.pair.range i p Prod.snd_surjective he,hc,hm]

theorem combine_ker : Nat.card d.combine.ker = 2 := by
  rw [← d.signs]
  let f : d.combine.ker → (powMonoidHom 2 : F →* F).ker := fun x =>
    ⟨x.val.1,by
      have he : d.j x.val.1 * x.val.2.val = 1 := x.prop
      have ht := congrArg d.n he
      rw [map_mul,d.nj,MonoidHom.mem_ker.mp x.val.2.prop,mul_one,map_one] at ht
      exact ht⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro x y h
    have h1 : x.val.1 = y.val.1 := congrArg Subtype.val h
    have hx : d.j x.val.1 * x.val.2.val = 1 := x.prop
    have hy : d.j y.val.1 * y.val.2.val = 1 := y.prop
    rw [h1] at hx
    exact Subtype.ext (Prod.ext h1 (Subtype.ext (mul_left_cancel (hx.trans hy.symm))))
  intro a
  have ha : a.val^2 = 1 := a.prop
  let v : d.n.ker := ⟨(d.j a.val)⁻¹,by rw [MonoidHom.mem_ker,map_inv,d.nj,ha,inv_one]⟩
  exact ⟨⟨(a.val,v),show d.j a.val * (d.j a.val)⁻¹ = 1 from mul_inv_cancel _⟩,rfl⟩

theorem disjoint : d.pair.range ⊓ d.combine.ker = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨⟨x,rfl⟩,hx⟩
  have h : x^2 = 1 := (d.combine_pair x).symm.trans hx
  have hs := d.torsion x h
  have hn : d.n x = 1 := d.inj (by rw [d.norm,hs,← pow_two,h,map_one])
  exact Prod.ext hn ((d.delta_one x).mpr ((d.fixed x).mp hs))

theorem combine_range : d.combine.range = (sq F).comap d.n := by
  ext x
  change (∃ z : F × d.n.ker, d.j z.1 * z.2.val = x) ↔ ∃ y : F, y^2 = d.n x
  constructor
  · rintro ⟨⟨a,v⟩,rfl⟩
    exact ⟨a,by rw [map_mul,d.nj,MonoidHom.mem_ker.mp v.prop,mul_one]⟩
  · rintro ⟨a,ha⟩
    let v : d.n.ker := ⟨x / d.j a,by rw [MonoidHom.mem_ker,map_div,d.nj,ha,div_self']⟩
    exact ⟨(a,v),show d.j a * (x / d.j a) = x from mul_div_cancel _ _⟩

theorem combine_map : d.pair.range.map d.combine = sq U := by
  rw [← MonoidHom.range_comp]
  exact congrArg MonoidHom.range (MonoidHom.ext d.combine_pair)

theorem unit_index (h : (sq U).index = (sq F).index^2) (hp : 0 < (sq F).index) :
    d.delta.range.index = 2 * d.n.range.index := by
  have he := index_image _ _ d.disjoint
  rw [d.combine_map,d.combine_ker,d.pair_index,d.combine_range,index_comap] at he
  have hs : sq F ≤ d.n.range := by
    rintro _ ⟨a,rfl⟩
    exact ⟨d.j a,d.nj a⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp 2)
  calc
    _ = ((sq F).index*d.delta.range.index*(sq F).relIndex d.n.range)*d.n.range.index := by
      rw [mul_assoc _ ((sq F).relIndex _),relIndex_mul_index hs,pow_two]
      ac_rfl
    _ = _ := by rw [← he,h]; ac_rfl

end UnitData
end Density.Norms
