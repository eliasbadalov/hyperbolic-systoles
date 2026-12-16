import EveryGenus37.BoundsMatching
import Mathlib.Data.Fintype.BigOperators

/-! Realizing the minimum counts by disjoint pairs and restricting them
to an arbitrary required profile size. -/
noncomputable section
namespace EveryGenus37.Bounds
open Finset

variable {S I O : Type*} [Fintype I] [Fintype O]

theorem disjoint_pairs (hit : O → I → Bool → S → Bool) (s : S)
    (unique : ∀ o p i b c, hit o i b s → hit p i c s → o = p ∧ b = c) :
    ∃ pick : Fin (matched hit s) → Bool → I,
      (∀ j, ∃ o, ∀ b, hit o (pick j b) b s) ∧
      ∀ j k b c, pick j b = pick k c → j = k ∧ b = c := by
  let L (o : O) := min (hits (hit o) true s) (hits (hit o) false s)
  let T (o : O) (b : Bool) := univ.filter fun i => hit o i b s
  have h (o : O) (b : Bool) : L o ≤ (T o b).card := by
    cases b
    · exact min_le_right _ _
    · exact min_le_left _ _
  let u (o : O) (j : Fin (L o)) (b : Bool) : T o b :=
    (T o b).equivFin.symm (Fin.castLE (h o b) j)
  have hu (o : O) (j : Fin (L o)) (b : Bool) : hit o (u o j b) b s :=
    (mem_filter.mp (u o j b).property).2
  have inj (o : O) (j k : Fin (L o)) (b : Bool) (e : (u o j b : I) = (u o k b : I)) :
      j = k := by
    have ee := (T o b).equivFin.symm.injective
      (show u o j b = u o k b from Subtype.ext e)
    have eqval := congrArg Fin.val ee
    exact Fin.ext eqval
  let J := Σ o, Fin (L o)
  let v (j : J) (b : Bool) := (u j.1 j.2 b : I)
  have hv (j k : J) (b c : Bool) (e : v j b = v k c) : j = k ∧ b = c := by
    obtain ⟨o,j⟩ := j
    obtain ⟨p,k⟩ := k
    change (u o j b : I) = (u p k c : I) at e
    have left := hu o j b
    rw [e] at left
    obtain ⟨rfl,rfl⟩ := unique _ _ _ _ _ left (hu p k c)
    obtain rfl := inj o j k b e
    exact ⟨rfl,rfl⟩
  have card : Fintype.card J = matched hit s := by
    simp only [J, Fintype.card_sigma, Fintype.card_fin, matched, L]
  let f := (Fintype.equivFinOfCardEq card).symm
  refine ⟨fun j => v (f j), fun j => ⟨(f j).1, hu _ _⟩, ?_⟩
  intro j k b c e
  obtain ⟨a,d⟩ := hv (f j) (f k) b c e
  exact ⟨f.injective a,d⟩

theorem enough_pairs (hit : O → I → Bool → S → Bool) (s : S)
    (unique : ∀ o p i b c, hit o i b s → hit p i c s → o = p ∧ b = c) :
    2 * matched hit s ≤ Fintype.card I := by
  obtain ⟨p,_,hp⟩ := disjoint_pairs hit s unique
  have h : Function.Injective (fun j : Bool × Fin (matched hit s) => p j.2 j.1) := by
    intro j k e
    obtain ⟨a,b⟩ := hp _ _ _ _ e
    exact Prod.ext b a
  simpa using Fintype.card_le_of_injective _ h

/-- Label the pairs that survive a deletion. The output can index any
subset of the required size, with no nesting condition between profiles. -/
theorem trim_pairs {R : Type*} [Fintype R] (p : R → ℕ) (keep : Finset R)
    {J : ℕ} (h : J ≤ ∑ i ∈ keep, p i) :
    ∃ f : Fin J → (Σ i : keep, Fin (p i)), Function.Injective f := by
  classical
  let T := Σ i : keep, Fin (p i)
  have a : J ≤ Fintype.card T := by
    simp only [T, Fintype.card_sigma, Fintype.card_fin]
    change J ≤ ∑ i ∈ keep.attach, p i
    rw [Finset.sum_attach]
    exact h
  refine ⟨fun i => (Fintype.equivFin T).symm (Fin.castLE a i), ?_⟩
  intro i j e
  have eqval := congrArg Fin.val ((Fintype.equivFin T).symm.injective e)
  exact Fin.ext eqval

end EveryGenus37.Bounds
