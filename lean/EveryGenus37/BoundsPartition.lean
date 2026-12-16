import EveryGenus37.BoundsOrbits
import EveryGenus37.BoundsNonunit
import EveryGenus37.BoundsSelection
import EveryGenus37.BoundsDisjoint

/-! The full row estimate using the fourth-root partition. -/
noncomputable section
namespace EveryGenus37.Bounds
open Finset
open scoped Classical

variable {A : Type} [CommRing A] [Fintype A] [DecidableEq A] {i : A}

omit [Fintype A] [DecidableEq A] in
theorem sides_iff (o : OrbitIndex i) (x : A) :
    x ∈ o.val ↔ x ∈ side o true ∨ x ∈ side o false := by
  rw [← sides_union, mem_union]

theorem partition_value (hi : i ^ 2 = -1) (h2 : (2 : A) ≠ 0) (x : A) :
    flag (decide (x ∈ badSet A)) +
      ∑ o : OrbitIndex i, (flag (decide (x ∈ side o true)) +
        flag (decide (x ∈ side o false))) = 1 := by
  have light (o : OrbitIndex i) :
      flag (decide (x ∈ side o true)) + flag (decide (x ∈ side o false)) =
        if x ∈ o.val then (1 : ℝ) else 0 := by
    have dis : Disjoint (side o true) (side o false) := sides_disjoint hi h2 (rep_data o).1
    simp only [sides_iff]
    by_cases l : x ∈ side o true
    · have r : x ∉ side o false := disjoint_left.mp dis l
      simp [flag,l,r]
    · simp [flag,l]
  simp_rw [light]
  by_cases hx : IsUnit x
  · let p : OrbitIndex i := ⟨four i x, x, hx, rfl⟩
    have hp : x ∈ p.val := by simp [p, four]
    rw [sum_eq_single_of_mem p (mem_univ p)]
    · simp [hp, flag, badSet, hx]
    intro o _ ne
    apply ite_eq_right
    intro ho
    apply ne
    apply Subtype.ext
    rw [(rep_data o).2] at ho ⊢
    exact (four_mem hi ho).symm
  · have h (o : OrbitIndex i) : x ∉ o.val := by
      rw [(rep_data o).2]
      exact fun e => hx (four_unit hi (rep_data o).1 e)
    simp [flag, badSet, hx, h]

theorem orbit_card (hi : i ^ 2 = -1) (h2 : (2 : A) ≠ 0) :
    (Fintype.card (OrbitIndex i) : ℝ) ≤ (Fintype.card A : ℝ) / 4 := by
  have h := sum_congr (s₁ := (univ : Finset A)) rfl (fun x _ => partition_value hi h2 x)
  rw [sum_add_distrib, sum_comm (s := (univ : Finset A)) (t := (univ : Finset (OrbitIndex i)))] at h
  have cost (o : OrbitIndex i) (b : Bool) :
      ∑ x : A, flag (decide (x ∈ side o b)) = (2 : ℝ) := by
    simp [flag,side_card hi h2]
  simp only [sum_add_distrib, cost, sum_const, card_univ, nsmul_eq_mul] at h
  have hn : 0 ≤ ∑ x : A, flag (decide (x ∈ badSet A)) := by
    apply sum_nonneg
    intro x _
    unfold flag
    split <;> norm_num
  linarith only [h,hn]

variable {I S : Type} [Fintype I] [Fintype S]

def orbitHit (i : A) (u : I → S → A) (o : OrbitIndex i) (j : I) (b : Bool) (s : S) :=
  decide (u j s ∈ side o b)

theorem row_bound {w : S → ℝ} {u : I → S → A} {m Q : ℝ}
    (hw : ∀ s, 0 ≤ w s) (total : ∑ s, w s = 1)
    (hr : (Fintype.card I : ℝ) = 2 ^ 240) (hm : 0 < m) (hm' : m ≤ 2 ^ 108)
    (hq : 2 ^ 32 ≤ Q) (size : (Fintype.card A : ℝ) = m ^ 2)
    (nb : (badSet A).card * Q ≤ Fintype.card A)
    (hi : i ^ 2 = -1) (h2 : (2 : A) ≠ 0)
    (one : ∀ j, UniformTest w (u j) (1 / 100000000))
    (two : ∀ j k, j ≠ k → UniformTest w (fun s => (u j s, u k s)) (1 / 100000000)) :
    avg w (fun s => (Fintype.card I : ℝ) - 2 * matched (orbitHit i u) s) <
      Fintype.card I * (1 / 1000 : ℝ) := by
  apply row_cost (bad := fun j s => decide (u j s ∈ badSet A))
    hw total hr hm hm' hq (ε := 1 / 100000000) (by norm_num) le_rfl
  · rw [← size]
    exact orbit_card hi h2
  · exact fun _ _ => partition_value hi h2 _
  · exact fun j => nonunit_cost (by linarith : 0 < Q) (by norm_num) nb (one j)
  · exact fun o => tests_of_uniform size one two (fun _ => side o) (fun _ => side_card hi h2 o)

omit [Fintype S] in
theorem row_maps (hi : i ^ 2 = -1) (h2 : (2 : A) ≠ 0) (u : I → S → A) (s : S) :
    ∃ p : Fin (matched (orbitHit i u) s) → Bool → I,
      (∀ j k b c, p j b = p k c → j = k ∧ b = c) ∧
      (∀ j b, IsUnit (u (p j b) s)) ∧
      ∀ j, u (p j false) s = i * u (p j true) s ∨
        u (p j false) s = -(i * u (p j true) s) := by
  obtain ⟨p,hp,inj⟩ := disjoint_pairs (orbitHit i u) s
    (fun _ _ _ _ _ h k => side_unique hi h2 (of_decide_eq_true h) (of_decide_eq_true k))
  refine ⟨p,inj,?_,?_⟩
  · intro j b
    obtain ⟨o,h⟩ := hp j
    have a : u (p j b) s ∈ side o b := of_decide_eq_true (h b)
    have e : u (p j b) s ∈ o.val := by
      exact (sides_iff _ _).mpr (by cases b; exact Or.inr a; exact Or.inl a)
    rw [(rep_data o).2] at e
    exact four_unit hi (rep_data o).1 e
  · intro j
    obtain ⟨o,h⟩ := hp j
    exact signed_pair (o := o) (of_decide_eq_true (h true)) (of_decide_eq_true (h false))

end EveryGenus37.Bounds
