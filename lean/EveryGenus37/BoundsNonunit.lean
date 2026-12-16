import EveryGenus37.BoundsConditional
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! Counting nonunits by reduction to the residue field. -/
noncomputable section
namespace EveryGenus37.Bounds
open Finset
open scoped Classical

def badSet (A : Type) [CommRing A] [Fintype A] : Finset A := {a | ¬IsUnit a}

theorem nonunit_count {A K : Type} [CommRing A] [CommRing K] [Fintype A] [Fintype K]
    (g : A →+* K) (surj : Function.Surjective g)
    (h : ∀ x, ¬IsUnit x → g x = 0) :
    (badSet A).card * Fintype.card K ≤ Fintype.card A := by
  choose r hr using surj
  let v (p : (badSet A) × K) := p.1.val + r p.2
  have red (p : (badSet A) × K) : g (v p) = p.2 := by
    unfold v
    rw [map_add, h _ (mem_filter.mp p.1.prop).2, hr, zero_add]
  have inj : Function.Injective v := by
    intro p q e
    have eq : p.2 = q.2 := (red p).symm.trans ((congrArg g e).trans (red q))
    refine Prod.ext (Subtype.ext ?_) eq
    unfold v at e
    rw [eq] at e
    exact add_right_cancel e
  simpa using Fintype.card_le_of_injective _ inj

theorem nonunit_power {R : Type} [CommRing R] (P : Ideal R) [P.IsMaximal] {k : ℕ}
    (hk : 0 < k) [Fintype (R ⧸ P)] [Fintype (R ⧸ P ^ k)] :
    (badSet (R ⧸ P ^ k)).card * Fintype.card (R ⧸ P) ≤ Fintype.card (R ⧸ P ^ k) := by
  have le : P ^ k ≤ P := Ideal.pow_le_self hk.ne'
  apply nonunit_count (Ideal.Quotient.factor le) (Ideal.Quotient.factor_surjective le)
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
  by_contra h
  exact hx (Ideal.Quotient.isUnit_mk_pow_of_notMem P h)

theorem nonunit_cost {S A : Type} [Fintype S] [CommRing A] [Fintype A] [DecidableEq A]
    {w : S → ℝ} {u : S → A} {Q ε : ℝ} (hq : 0 < Q) (he : 0 ≤ ε)
    (size : (badSet A).card * Q ≤ Fintype.card A) (h : UniformTest w u ε) :
    avg w (fun s => flag (decide (u s ∈ badSet A))) ≤ (1 + ε) / Q := by
  have test (i : Unit) (a : A) : avg w (atom (fun _ : Unit => u) i a) ≤
      (1 + ε) / (Fintype.card A : ℝ) := by
    have t := (abs_le.mp (h a)).2
    change mass w u a ≤ _
    rw [add_div, div_eq_mul_one_div ε]
    linarith only [t]
  have a : ∀ i a, avg w (atom (fun _ : Unit => u) i a) ≤
      (1 + ε) / (Real.sqrt (Fintype.card A)) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    exact test
  apply (subset_cost a () (badSet A)).trans
  rw [Real.sq_sqrt (Nat.cast_nonneg _), ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) hq).mpr
  have e := mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ 1 + ε)
  linarith only [e]

end EveryGenus37.Bounds
