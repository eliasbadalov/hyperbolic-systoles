import EveryGenus37.BanksPiece

/-! Lifts to one closed side of a slit. The input space can be a
closed half-disk, a quadrant of a square-root chart or a path. -/

open Set
open scoped UpperHalfPlane Classical

noncomputable section
namespace EveryGenus37.Banks
open Slit

variable {ι T : Type} [TopologicalSpace T] {L : ℝ} {W : ι → Frames}

def side (positive : Bool) (w : Frames) (z : ℍ) : Prop :=
  if positive then 0 ≤ (w⁻¹ • z).re else (w⁻¹ • z).re ≤ 0

def signed (L : ℝ) (positive : Bool) (s : ℝ) : AddCircle L :=
  if positive then (s : AddCircle L) else -(s : AddCircle L)

theorem signed_norm (hL : 0 < L) (positive : Bool) {s : ℝ} (hs : s ∈ Icc 0 (L / 2)) :
    ‖signed L positive s‖ = s := by
  have h : |s| ≤ |L| / 2 := by rw [abs_of_nonneg hs.1, abs_of_pos hL]; exact hs.2
  have he := (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr h
  rw [abs_of_nonneg hs.1] at he
  cases positive <;> simp [signed, he]

theorem signed_neg (positive : Bool) (s : ℝ) :
    signed L (!positive) s = -signed L positive s := by
  cases positive <;> simp [signed]

def clear (W : ι → Frames) (L : ℝ) (i : ι) (z : ℍ) : Prop :=
  ∀ j, j ≠ i → ∀ s ∈ Icc 0 (L / 2), z ≠ path (W j) s

private def coords (W : ι → Frames) (L : ℝ) (i : ι) (positive : Bool) (z : ℍ)
    (j : ι) : AddCircle L :=
  if j = i then signed L positive (param (W i) L z) else canonical (W j) L z

def halfLift (hL : 0 < L) (i : ι) (positive : Bool) (f : C(T,ℍ))
    (hf : ∀ t, side positive (W i) (f t)) (ha : ∀ t, clear W L i (f t)) :
    C(T, Many W L) where
  toFun t := ⟨(f t, coords W L i positive (f t)), by
    intro j
    by_cases e : j = i
    · subst j
      change (f t, coords W L i positive (f t) i) ∈ Cut (W i) L
      have h := hf t
      cases positive
      · exact Or.inr ⟨h, by simp [coords, signed]⟩
      · exact Or.inl ⟨h, by simp [coords, signed]⟩
    simp only [coords, ite_eq_right e]
    exact canonical_mem _ _ _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (f.continuous.prodMk (continuous_pi ?_)) _
    intro j
    by_cases e : j = i
    · subst j
      have h := (wrap L).continuous.comp ((param_continuous (W i) L).comp f.continuous)
      cases positive
      · simp only [coords, signed, Bool.false_eq_true, ite_false, ite_true]
        exact h.neg
      · simp only [coords, signed, ite_true]
        exact h
    simpa only [coords, ite_eq_right e] using
      canonical_continuous (W j) hL f.continuous (fun t => ha t j e)

variable (hL : 0 < L) (i : ι) (positive : Bool) (f : C(T,ℍ))
    (hf : ∀ t, side positive (W i) (f t)) (ha : ∀ t, clear W L i (f t))

theorem halfLift_fst (t : T) : (halfLift hL i positive f hf ha t).val.1 = f t := rfl

theorem halfLift_coord (t : T) :
    (halfLift hL i positive f hf ha t).val.2 i = signed L positive (param (W i) L (f t)) :=
  ite_eq_left rfl

theorem halfLift_boundary [DecidableEq ι] (hd : DisjointCuts W L)
    (t : T) {s : ℝ} (hs : s ∈ Icc 0 (L / 2)) (he : f t = path (W i) s) :
    halfLift hL i positive f hf ha t = boundaryMany hL hd i (signed L positive s) := by
  apply eq_boundary
  · rw [halfLift_fst, signed_norm hL positive hs, he]
  · rw [halfLift_coord, he, param_on_line _ hL, min_eq_right hs.2, max_eq_right hs.1]

theorem halfLift_off (t : T) (ht : ∀ s ∈ Icc 0 (L / 2), f t ≠ path (W i) s) :
    halfLift hL i positive f hf ha t = canonicalLift W L (f t) := by
  apply Eq.symm
  apply canonical_lift_of_away hL (halfLift hL i positive f hf ha t)
  intro h
  obtain ⟨j,s,hs,he⟩ := mem_iUnion.mp h
  by_cases e : j = i
  · subst j
    exact ht s hs he.symm
  exact ha t j e s hs he.symm

end EveryGenus37.Banks
