import Density.IdealDescent
import Density.Avoid

open NumberField
open scoped NumberField nonZeroDivisors
namespace Density.Tower

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def Represents (k : Type) [Field k] [Algebra k L] (x y : L) : Prop :=
  ∃ (t : k) (b : L), y = x * algebraMap k L t * b^2

theorem Represents.mul {x y u v : L} (hx : Represents k x y) (hu : Represents k u v) :
    Represents k (x*u) (y*v) := by
  obtain ⟨t,b,rfl⟩ := hx
  obtain ⟨s,c,rfl⟩ := hu
  refine ⟨t*s,b*c,?_⟩
  rw [map_mul]
  ring

theorem Represents.trans {x y z : L} (hx : Represents k x y) (hy : Represents k y z) :
    Represents k x z := by
  obtain ⟨t,b,rfl⟩ := hx
  obtain ⟨s,c,rfl⟩ := hy
  refine ⟨t*s,b*c,?_⟩
  rw [map_mul]
  ring

theorem Represents.stable {x y : L} (hr : Represents k x y) (hx : Stable k x) :
    Stable k y := by
  obtain ⟨t,b,rfl⟩ := hr
  intro g
  obtain ⟨u,hu⟩ := hx g
  by_cases h : b = 0
  · exact ⟨0,by simp [h]⟩
  refine ⟨u * g b / b,?_⟩
  rw [map_mul,map_mul,g.commutes,map_pow,hu]
  field_simp

theorem Invariant.stable {x : Lˣ} (h : Invariant k x) : Stable k (x:L) := by
  intro g
  obtain ⟨y,hy⟩ := h g
  refine ⟨y,?_⟩
  have he := congrArg Units.val (div_eq_iff_eq_mul.mp hy)
  rw [Units.val_mul,Units.val_mul] at he
  rw [pow_two,mul_comm]
  exact he

theorem rep_same {x y v : Lˣ} {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : Represents k ((x:L)*v) a) (hy : Represents k ((y:L)*v) b)
    (hs : IsSquare (a*b)) : Same k x y := by
  have ht := hx.mul hy
  obtain ⟨t,u,hu⟩ := ht
  obtain ⟨w,hw⟩ := hs
  have hn : w ≠ 0 := by intro h; apply mul_ne_zero ha hb; rw [hw,h,zero_mul]
  have he := hu.symm.trans hw
  have hn' : (x:L)*v*((y:L)*v)*algebraMap k L t*u^2 ≠ 0 := he.symm ▸ mul_ne_zero hn hn
  have htn := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn').1).2
  have hun : u ≠ 0 := fun h => (mul_ne_zero_iff.mp hn').2 (by rw [h]; simp)
  let d := w / ((y:L) * v * u)
  have hd : d ≠ 0 := div_ne_zero hn (mul_ne_zero (mul_ne_zero y.ne_zero v.ne_zero) hun)
  let c := Units.mk0 d hd
  have eq : ((x / y / c^2 : Lˣ) : L) = (algebraMap k L t)⁻¹ := by
    rw [Units.val_div_eq_div_val,Units.val_div_eq_div_val,Units.val_pow_eq_pow_val]
    change (x:L) / y / d^2 = _
    unfold d
    rw [div_pow,pow_two w,← he]
    field_simp
  refine ⟨c,fun g => Units.ext ?_⟩
  change g ((x / y / c^2 : Lˣ) : L) = _
  rw [eq,map_inv₀,g.commutes]

variable [NumberField k] [NumberField L]

theorem integer_rep (k : Type) [Field k] [Algebra k L] (x : Lˣ) :
    ∃ a : 𝓞 L, a ≠ 0 ∧ Represents k (x:L) (a:L) := by
  obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective (𝓞 L) (x:L)
  have hn : (v:L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hv)
  have he' : (u:L) = (x:L)*v := (div_eq_iff hn).mp he
  have hu : u ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mp (show (u:L) ≠ 0 by rw [he']; exact mul_ne_zero x.ne_zero hn)
  refine ⟨u*v,mul_ne_zero hu (mem_nonZeroDivisors_iff_ne_zero.mp hv),1,v,?_⟩
  change (u:L)*v = _
  rw [he',map_one]
  ring

end Density.Tower
