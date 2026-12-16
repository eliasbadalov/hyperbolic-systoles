import Density.Layout
import Density.Level

open NumberField Module Finset
open scoped NumberField Classical
noncomputable section
namespace Density

def signValue {R : Type*} [Ring R] (b : Bool) : R := if b then -1 else 1

theorem sign_mul {R : Type*} [Ring R] (a b : Bool) :
    (signValue a:R) * signValue b = signValue (a ^^ b) := by
  cases a <;> cases b <;> simp [signValue]

namespace Layout
variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]
    {D : ℕ} (v : Layout k E D)

abbrev Bit := Σ p : v.S, PairIndex (v.child p) (v.parent p)
abbrev Choices := v.Bit → Bool

theorem bit_count [IsGalois k E] (hk : finrank ℚ k = 2) :
    4 * Nat.card v.Bit = finrank ℚ E * v.S.card := by
  rw [Bit, Nat.card_sigma, mul_sum]
  have he (p : v.S) : 4 * Nat.card (PairIndex (v.child p) (v.parent p)) = finrank ℚ E := by
    rw [show 4 = 2*2 by decide, mul_assoc, (v.plan p).rows.count,
      IsGalois.card_aut_eq_finrank, ← finrank_mul_finrank ℚ k E, hk]
  simp only [he, sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]

def atBit (p : v.S) (g : E ≃ₐ[k] E) : v.Bit :=
  ⟨p, ((v.plan p).rows.index g).2⟩

def place (p : v.S) (g : E ≃ₐ[k] E) := (v.plan p).orbit.atPrime g

structure Represents (m : 𝓞 E) (a : v.Choices) (z : 𝓞 E) : Prop where
  one : m ∣ z-1
  sign : ∀ p g, z - signValue (a (v.atBit p g)) ∈ v.place p g

variable {v} {m z y : 𝓞 E} {a b : v.Choices}

theorem represents_exists (h : v.Fits m) (a : v.Choices) :
    ∃ z, v.Represents m a z := by
  have local_crt (p : v.S) : ∃ x : 𝓞 E,
      ∀ g, x - signValue (a (v.atBit p g)) ∈ v.place p g :=
    crt_elements _ (fun _ _ hne => (v.plan p).orbit.distinct hne) _
  choose x hx using local_crt
  obtain ⟨z,hz,hu⟩ := v.combine 1 m
    (fun p => (v.plan p).coprime (h.local_fit p)) x
  refine ⟨z,hz,fun p g => ?_⟩
  have hd := ((v.plan p).orbit.test (z-x p) 1).mp (hu p) g
  have he := ((v.plan p).orbit.translated g _ _).mpr hd
  rw [pow_one] at he
  rw [← sub_add_sub_cancel z (x p)]
  exact Ideal.add_mem _ he (hx p g)

theorem represents_one (v : Layout k E D) (m : 𝓞 E) : v.Represents m (fun _ => false) 1 := by
  exact ⟨by simp, fun p g => by simp [signValue]⟩

theorem Represents.mul (hz : v.Represents m a z) (hy : v.Represents m b y) :
    v.Represents m (fun i => a i ^^ b i) (z*y) := by
  constructor
  · rw [show z*y-1 = z*(y-1) + (z-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hy.one _) hz.one
  intro p g
  rw [← sign_mul, ← Ideal.Quotient.eq, map_mul, map_mul,
    Ideal.Quotient.eq.mpr (hz.sign p g), Ideal.Quotient.eq.mpr (hy.sign p g)]

theorem Represents.unique (h : v.Fits m) (hz : v.Represents m a z)
    (hy : v.Represents m a y) : z-y ∈ levelIdeal D m := by
  rw [levelIdeal, Ideal.mem_span_singleton, fullLevel]
  apply h.coprime.symm.mul_dvd
  · rw [v.product, Nat.cast_prod]
    apply prod_dvd_of_coprime
    · exact fun p hp q hq hne => v.pair_coprime (p := ⟨p,hp⟩) (q := ⟨q,hq⟩)
        (fun e => hne (congrArg Subtype.val e))
    intro p hp
    let q : v.S := ⟨p,hp⟩
    have he (g : E ≃ₐ[k] E) : z-y ∈ v.place q g := by
      simpa only [sub_sub_sub_cancel_right] using
        (v.place q g).sub_mem (hz.sign q g) (hy.sign q g)
    have ht := ((v.plan q).orbit.test (z-y) 1).mpr fun g =>
      ((v.plan q).orbit.translated g _ _).mp (by rw [pow_one]; exact he g)
    rwa [pow_one] at ht
  · simpa only [sub_sub_sub_cancel_right] using dvd_sub hz.one hy.one

theorem Represents.sq (h : v.Fits m) (hz : v.Represents m a z) :
    (Ideal.Quotient.mk (levelIdeal D m) z)^2 = 1 := by
  have ht := hz.mul hz
  simp only [Bool.xor_self] at ht
  rw [pow_two, ← map_mul, ← map_one (Ideal.Quotient.mk (levelIdeal D m))]
  exact Ideal.Quotient.eq.mpr (ht.unique h (represents_one v m))

end Layout
end Density
