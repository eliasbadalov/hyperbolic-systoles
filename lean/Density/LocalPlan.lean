import Density.Lift
import Density.Rows

open NumberField Finset
open scoped Classical NumberField
noncomputable section
namespace Density

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]
  {p d : ℕ} {H K : Subgroup (E ≃ₐ[k] E)}

structure LocalPlan (p d : ℕ) (H K : Subgroup (E ≃ₐ[k] E)) where
  orbit : SplitOrbit k E p
  rows : Rows H K
  residue : 𝓞 E
  square : ∀ g, ((d : orbit.reduction.R) * component orbit.reduction g residue)^2 =
    if (rows.index g).1 then -1 else 1

theorem plan_exists (o : SplitOrbit k E p) (v : Rows H K) (hp : p.Prime)
    (ho : 2 < p) (hd : ¬ p ∣ d) : Nonempty (LocalPlan p d H K) := by
  obtain ⟨t,ht⟩ := o.root hp ho
  obtain ⟨u,hu⟩ := (unit_mod_square (R := o.reduction.R) hp hd).exists_right_inv
  obtain ⟨x,hx⟩ := o.components_onto (fun g => u * (if (v.index g).1 then -t else 1))
  refine ⟨⟨o,v,x,fun g => ?_⟩⟩
  rw [hx, ← mul_assoc, hu, one_mul]
  split <;> simp [ht]

/-- The trace deposit after prescribing the square of d times the level. -/
theorem deposit_eq {R : Type*} [CommRing R] {m w d : R} {b a : Bool}
    (hm : (d*m)^2 = if b then -1 else 1)
    (hx : m^2*w = (if a then -2 else 2) - 2) :
    w = d^2 * (if a then (if b then 4 else -4) else 0) := by
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at *
  · linear_combination d^2 * hx - w * hm
  · linear_combination w * hm - d^2 * hx
  · linear_combination d^2 * hx - w * hm
  · linear_combination w * hm - d^2 * hx

namespace LocalPlan
variable (v : LocalPlan p d H K)

def Compatible (m : 𝓞 E) : Prop := (p : 𝓞 E)^2 ∣ m - v.residue

lemma square_at {m : 𝓞 E} (h : v.Compatible m) (g : E ≃ₐ[k] E) :
    ((d:v.orbit.reduction.R) * component v.orbit.reduction g m)^2 =
      if (v.rows.index g).1 then -1 else 1 := by
  have he := (v.orbit.comp_zero g (m-v.residue)).mpr
    ((v.orbit.translated g _ _).mpr ((v.orbit.test _ _).mp h g))
  rw [map_sub, sub_eq_zero] at he
  rw [he, v.square]

def signed (g : E ≃ₐ[k] E) (a : PairIndex H K → Bool) := a (v.rows.index g).2

/-- The negative subset is now derived from a single global sign choice.
The same choice applies to both rows at every translate. -/
def pairing {m x w : 𝓞 E} (h : v.Compatible m) (a : PairIndex H K → Bool)
    (hx : x - 2 = m^2*w)
    (hs : ∀ g, component v.orbit.reduction g x = if v.signed g a then -2 else 2) :
    Pairing v.orbit.reduction H K w d where
  order := v.rows.order
  first := v.rows.first
  negative g := univ.filter fun u => a ((v.rows.index g).2.1, (v.rows.index g).2.2 * u)
  flip g := (v.rows.index g).1
  rule g b u := by
    let t := (v.rows.order g (b,u)).val
    have he := congrArg (component v.orbit.reduction (g*t)) hx
    rw [map_sub, map_ofNat, hs, map_mul, map_pow] at he
    have hr := deposit_eq (v.square_at h (g*t)) he.symm
    change component v.orbit.reduction (g*t) w = _
    unfold signed at hr
    unfold t at *
    rw [v.rows.align] at hr
    simpa only [deposits, mem_filter, mem_univ, true_and] using hr

end LocalPlan
end Density
