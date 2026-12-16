import Density.IntegralTrace
import Density.SplitTrace

open NumberField Finset
open scoped Classical NumberField
noncomputable section
namespace Density

variable {k E : Type} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]

def act (σ : E ≃ₐ[k] E) : 𝓞 E →+* 𝓞 E :=
  RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom

/-- A split prime-square reduction. A coordinate suffices if all its
Galois translates together see the entire quotient. -/
structure ReductionAt (k E : Type) [Field k] [Field E] [Algebra k E] (p : ℕ) where
  R : Type
  [ring : CommRing R]
  [char : CharP R (p^2)]
  ρ : 𝓞 E →+* R
  faithful : ∀ w : 𝓞 E, (∀ σ : E ≃ₐ[k] E, ρ (act σ w) = 0) → (p:𝓞 E)^2 ∣ w

attribute [instance] ReductionAt.ring ReductionAt.char

variable {p : ℕ} (c : ReductionAt k E p)

def component (g : E ≃ₐ[k] E) := c.ρ.comp (act g)

/-- The two rows biject onto the parent group. The first row is the
specified child and the matching of its opposite row can be arbitrary.
Here w = D²z. The row starting at g can have either orientation. -/
structure Pairing (c : ReductionAt k E p) (H K : Subgroup (E ≃ₐ[k] E)) (w : 𝓞 E) (d : ℕ) where
  order : (E ≃ₐ[k] E) → (Bool × H ≃ K)
  first : ∀ g (u : H), (order g (false,u)).val = u.val
  negative : (E ≃ₐ[k] E) → Finset H
  flip : (E ≃ₐ[k] E) → Bool
  rule : ∀ (g : E ≃ₐ[k] E) (b : Bool) (u : H),
    component c g (act (order g (b,u)).val w) =
      (d:c.R)^2 * deposits (negative g) 4 (b ^^ flip g) u

variable {c} {H K : Subgroup (E ≃ₐ[k] E)} {w : 𝓞 E} {d : ℕ}

theorem Pairing.cancel (q : Pairing c H K w d) :
    (p:𝓞 E)^2 ∣ integralTrace K w := by
  apply c.faithful
  intro g
  change component c g (∑ v : K, act v.val w) = 0
  rw [map_sum, ← Equiv.sum_comp (q.order g) (fun v : K => component c g (act v.val w))]
  simp only [q.rule, ← mul_sum]
  have he := parent_cancel (q.negative g) (4:c.R)
  rw [split_trace, Fintype.sum_prod_type, Fintype.sum_bool] at he
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases h : q.flip g
  · simp only [Bool.xor_false, he, mul_zero]
  · simp only [Bool.xor_true, Bool.not_true, Bool.not_false]
    rw [add_comm, he, mul_zero]

theorem Pairing.child (q : Pairing c H K w d) (g : E ≃ₐ[k] E) :
    component c g (integralTrace H w) =
    (d:c.R)^2 * Algebra.trace c.R (H → c.R)
      (deposits (q.negative g) 4 (q.flip g)) := by
  rw [split_trace, mul_sum]
  change component c g (∑ u : H, act u.val w) = _
  rw [map_sum]
  refine sum_congr rfl fun u _ => ?_
  simpa only [q.first, Bool.false_xor] using q.rule g false u

theorem Pairing.detect (q : Pairing c H K w d) {j : ℕ} (hp : p.Prime)
    (ho : 2 < p) (hd : ¬p ∣ d) (hc : Nat.card H = 2^j)
    (hj : 2^j < p^2) (g : E ≃ₐ[k] E) (hg : (q.negative g).Nonempty) :
    integralTrace H w ≠ 0 := by
  intro hz
  have he := q.child g
  rw [hz, map_zero] at he
  exact detect_child (R := c.R) hp ho hd (Nat.card_eq_fintype_card.symm.trans hc) hj
    _ hg _ he.symm

omit [FiniteDimensional k E] in
theorem Pairing.positive (q : Pairing c H K w d) (h : ∀ g, q.negative g = ∅) :
    (p:𝓞 E)^2 ∣ w := by
  apply c.faithful
  intro g
  have he := q.rule g false (1:H)
  rw [q.first] at he
  have h1 : act (1:H).val w = w := rfl
  rw [h1] at he
  change component c g w = 0
  simpa [h, deposits] using he

end Density
