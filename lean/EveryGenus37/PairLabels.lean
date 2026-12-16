import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.Ring

/-! Turning selected disjoint residue pairs into independent central sign
labels. The involution on each row is the identity away from selected pairs. -/

open scoped Classical
namespace EveryGenus37

variable {R I : Type} {N : ℕ} {m : R → ℕ} {keep : Finset R}
    (f : ∀ j, Fin (m j) → Bool → I)
    (g : Fin N → (Σ j : keep, Fin (m j)))

def selected (a : Fin N) (b : Bool) : R × I :=
  ((g a).1.val,f (g a).1.val (g a).2 b)

theorem selected_inj (hf : ∀ j a b d e, f j a d = f j b e → a = b ∧ d = e)
    (hg : Function.Injective g) {a a' : Fin N} {b b' : Bool}
    (h : selected f g a b = selected f g a' b') : a = a' ∧ b = b' := by
  suffices hi : ∀ (x y : Σ j : keep, Fin (m j)), x.1.val = y.1.val →
      f x.1.val x.2 b = f y.1.val y.2 b' → x = y ∧ b = b' by
    obtain ⟨h1,h2⟩ := hi (g a) (g a') (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact ⟨hg h1,h2⟩
  rintro ⟨j,u⟩ ⟨k,v⟩ hj
  obtain rfl : j = k := Subtype.ext hj
  intro hv
  obtain ⟨rfl,rfl⟩ := hf j.val u v b b' hv
  exact ⟨rfl,rfl⟩

theorem pair_labels {A : R → Type} [∀ j, CommRing (A j)] (x : ∀ j, I → A j)
    (i : ∀ j, A j) (hi : ∀ j, i j ^ 2 = -1)
    (hf : ∀ j a b d e, f j a d = f j b e → a = b ∧ d = e)
    (hu : ∀ j a b, IsUnit (x j (f j a b)))
    (hx : ∀ j a, x j (f j a false) = i j * x j (f j a true) ∨
      x j (f j a false) = -(i j * x j (f j a true)))
    (hg : Function.Injective g) :
    ∃ (label : R → I → Option (Fin N)) (τ : R → I → I),
      (∀ a, ∃ j s, label j s = some a) ∧
      (∀ j, Function.Involutive (τ j)) ∧ (∀ j s, label j (τ j s) = label j s) ∧
      ∀ j s, label j s ≠ none → j ∈ keep ∧ τ j s ≠ s ∧ IsUnit (x j s) ∧
        (x j (τ j s)) ^ 2 = -((x j s)^2) := by
  let M (j : R) (s : I) := ∃ z : Fin N × Bool, selected f g z.1 z.2 = (j,s)
  let pick (j : R) (s : I) (h : M j s) := Classical.choose h
  let label (j : R) (s : I) := if h : M j s then some (pick j s h).1 else none
  let τ (j : R) (s : I) := if h : M j s then
    (selected f g (pick j s h).1 (!(pick j s h).2)).2 else s
  let row (a : Fin N) := (g a).1.val
  let slot (a : Fin N) (b : Bool) := f (row a) (g a).2 b
  have spec (a : Fin N) (b : Bool) :
      label (row a) (slot a b) = some a ∧ τ (row a) (slot a b) = slot a (!b) := by
    have h : M (row a) (slot a b) := ⟨(a,b),rfl⟩
    have h' : selected f g (pick _ _ h).1 (pick _ _ h).2 = selected f g a b :=
      Classical.choose_spec h
    obtain ⟨h1,h2⟩ := selected_inj f g hf hg h'
    unfold label τ
    rw [dite_eq_left h,dite_eq_left h,h1,h2]
    exact ⟨rfl,rfl⟩
  have found {j : R} {s : I} (h : M j s) : ∃ a b, j = row a ∧ s = slot a b := by
    obtain ⟨⟨a,b⟩,e⟩ := h
    exact ⟨a,b,congrArg Prod.fst e.symm,congrArg Prod.snd e.symm⟩
  refine ⟨label,τ,fun a => ⟨_,_,(spec a true).1⟩,?_,?_,?_⟩
  · intro j s
    by_cases h : M j s
    · obtain ⟨a,b,rfl,rfl⟩ := found h
      rw [(spec a b).2,(spec a (!b)).2,Bool.not_not]
    · have ht : τ j s = s := dite_eq_right h
      rw [ht,ht]
  · intro j s
    by_cases h : M j s
    · obtain ⟨a,b,rfl,rfl⟩ := found h
      rw [(spec a b).2,(spec a (!b)).1,(spec a b).1]
    · rw [show τ j s = s from dite_eq_right h]
  · intro j s hl
    have h : M j s := by
      by_contra hn
      exact hl (dite_eq_right hn)
    obtain ⟨a,b,rfl,rfl⟩ := found h
    rw [(spec a b).2]
    refine ⟨(g a).1.property,?_,hu _ _ _,?_⟩
    · intro he
      have hb := (hf (row a) (g a).2 (g a).2 (!b) b he).2
      cases b <;> contradiction
    · have hw : (x (row a) (slot a false))^2 = -((x (row a) (slot a true))^2) := by
        rcases hx (row a) (g a).2 with h | h <;>
          simp only [slot,h,neg_sq,mul_pow,hi,neg_one_mul]
      cases b
      · simp only [Bool.not_false,hw,neg_neg]
      · exact hw

end EveryGenus37
