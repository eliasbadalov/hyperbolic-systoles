import EveryGenus37.BoundsMoments
import Mathlib.Data.Fintype.Powerset

/-! Partition the units into four-element orbits and choose two signed
sides. Distinct orbits and their two sides are disjoint. -/
noncomputable section
namespace EveryGenus37.Bounds
open Finset
open scoped Classical
variable {A : Type} [CommRing A]

def four (i y : A) : Finset A := {y,-y,i*y,-(i*y)}

theorem four_mem {i x y : A} (hi : i ^ 2 = -1) (hx : x ∈ four i y) :
    four i x = four i y := by
  have h : i * (i * y) = -y := by rw [← mul_assoc, ← sq, hi, neg_one_mul]
  have neg (z : A) : four i (-z) = four i z := by
    ext u
    simp only [four, mem_insert, mem_singleton, neg_neg, mul_neg]
    tauto
  have rot : four i (i*y) = four i y := by
    ext u
    simp only [four, mem_insert, mem_singleton, h, neg_neg]
    tauto
  simp only [four, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rfl
  · exact neg _
  · exact rot
  · exact (neg _).trans rot

theorem unit_ne_neg {x : A} (h2 : (2 : A) ≠ 0) (hx : IsUnit x) : x ≠ -x := by
  intro e
  apply h2
  apply hx.mul_left_inj.mp
  rw [two_mul, zero_mul]
  exact eq_neg_iff_add_eq_zero.mp e

theorem iota_unit {i : A} (hi : i ^ 2 = -1) : IsUnit i :=
  isUnit_of_mul_isUnit_left (show IsUnit (i * i) by rw [← sq,hi]; exact isUnit_one.neg)

theorem four_unit {i x y : A} (hi : i ^ 2 = -1) (hy : IsUnit y) (hx : x ∈ four i y) :
    IsUnit x := by
  simp only [four, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  exacts [hy, hy.neg, (iota_unit hi).mul hy, ((iota_unit hi).mul hy).neg]

theorem sides_disjoint {i y : A} (hi : i ^ 2 = -1) (h2 : (2 : A) ≠ 0)
    (hy : IsUnit y) : Disjoint ({y,-y} : Finset A) {i*y,-(i*y)} := by
  have h1 : (1 : A) ≠ -1 := unit_ne_neg h2 isUnit_one
  have a : i*y ≠ y := by
    intro e
    have f : i = 1 := hy.mul_left_inj.mp (by rwa [one_mul])
    rw [f,one_pow] at hi
    exact h1 hi
  have b : i*y ≠ -y := by
    intro e
    have f : i = -1 := hy.mul_left_inj.mp (by rwa [neg_one_mul])
    rw [f,neg_sq,one_pow] at hi
    exact h1 hi
  rw [disjoint_left]
  intro z hz hz'
  simp only [mem_insert, mem_singleton] at hz hz'
  rcases hz with rfl | rfl
  · exact hz'.elim (Ne.symm a) (fun h => b (neg_eq_iff_eq_neg.mp h.symm))
  · exact hz'.elim (Ne.symm b) (fun h => a (neg_injective h.symm))

abbrev OrbitIndex (i : A) := {o : Finset A // ∃ y, IsUnit y ∧ o = four i y}

def rep {i : A} (o : OrbitIndex i) := o.property.choose

theorem rep_data {i : A} (o : OrbitIndex i) : IsUnit (rep o) ∧ o.val = four i (rep o) :=
  o.property.choose_spec

def side {i : A} (o : OrbitIndex i) (b : Bool) : Finset A :=
  if b then {rep o,-rep o} else {i * rep o,-(i * rep o)}

theorem side_card {i : A} (hi : i ^ 2 = -1) (h2 : (2 : A) ≠ 0)
    (o : OrbitIndex i) (b : Bool) : (side o b).card = 2 := by
  have h := (rep_data o).1
  cases b
  · simp [side, unit_ne_neg h2 ((iota_unit hi).mul h)]
  · simp [side, unit_ne_neg h2 h]

theorem sides_union {i : A} (o : OrbitIndex i) : side o true ∪ side o false = o.val := by
  rw [(rep_data o).2]
  ext
  simp [side, four]
  tauto

theorem side_unique {i x : A} (hi : i ^ 2 = -1) (h2 : (2 : A) ≠ 0)
    {o p : OrbitIndex i} {b c : Bool} (h : x ∈ side o b) (k : x ∈ side p c) :
    o = p ∧ b = c := by
  have eq (q : OrbitIndex i) (d : Bool) (hx : x ∈ side q d) : four i x = q.val := by
    have mem : x ∈ q.val := by
      rw [← sides_union]
      exact mem_union.mpr (by cases d; exact Or.inr hx; exact Or.inl hx)
    rw [(rep_data q).2] at mem ⊢
    exact four_mem hi mem
  have e : o = p := Subtype.ext ((eq o b h).symm.trans (eq p c k))
  subst p
  have d : Disjoint (side o true) (side o false) := sides_disjoint hi h2 (rep_data o).1
  refine ⟨rfl,?_⟩
  cases b <;> cases c
  · rfl
  · exact (disjoint_left.mp d k h).elim
  · exact (disjoint_left.mp d h k).elim
  · rfl

theorem signed_pair {i x y : A} {o : OrbitIndex i}
    (hx : x ∈ side o true) (hy : y ∈ side o false) : y = i*x ∨ y = -(i*x) := by
  simp [side] at hx hy
  rcases hx with rfl | rfl
  · exact hy
  · rw [mul_neg, neg_neg, or_comm]
    exact hy

end EveryGenus37.Bounds
