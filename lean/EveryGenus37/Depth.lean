import EveryGenus37.Stages

open Finset Real
noncomputable section
namespace EveryGenus37
open Bounds

def nu {k : ℕ} (p e : Fin k → ℕ) := ∑ i, (e i : ℝ) * weight (p i)
def nuOne {k : ℕ} (p : Fin k → ℕ) := ∑ i, weight (p i)
def degrees {k : ℕ} (j : ℕ) (i : Fin k) := if i.val < j then 2 else 1

theorem one_two {k : ℕ} (j : ℕ) (i : Fin k) : 1 ≤ degrees j i ∧ degrees j i ≤ 2 := by
  unfold degrees
  split <;> decide

theorem depth_sum {j k : ℕ} (h : j ≤ k) (p : ℕ → ℕ) :
    nu (fun i : Fin k => p i) (degrees j) =
      prefixSum (weight ∘ p) k + prefixSum (weight ∘ p) j := by
  let f := weight ∘ p
  have step (i : Fin k) : (degrees j i : ℝ) * weight (p i) =
      f i + (if i.val < j then f i else 0) := by
    unfold degrees
    split <;> simp [f,two_mul]
  unfold nu prefixSum
  simp_rw [step]
  rw [sum_add_distrib,Fin.sum_univ_eq_sum_range f,Fin.sum_univ_eq_sum_range
    (fun i => if i < j then f i else 0),← sum_filter]
  have hs : (range k).filter (fun i => i < j) = range j := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [hs]

theorem weight_upper {p b : ℕ} (hp : 0 < p) (hb : p < 2^b) : weight p ≤ (b : ℝ) := by
  apply (div_le_iff₀ logTwo).2
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hb.le)

theorem weight_lower {p b : ℕ} (hb : 2^b < p) : (b : ℝ) ≤ weight p := by
  apply (le_div_iff₀ logTwo).2
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hb.le)

theorem choose_marked_depth {t : ℝ} (l : 28300000 ≤ t) (u : t ≤ 56600000)
    {P : Fin 2097154 ↪o ℕ} (h : MarkBounds P) :
    let p := fun i : Fin (count t) => markAt P i
    (∀ i, (p i).Prime ∧ 2^16 < p i ∧ p i < 2^27) ∧ Function.Injective p ∧
    nuOne p ≤ 27*count t - 1700000 ∧
    ∃ j < count t,
      (seedBits t : ℝ) + 20 ≤ t + 200 - nu p (degrees j) ∧
      t + 200 - nu p (degrees j) < (seedBits t : ℝ) + 47 := by
  let w := weight ∘ markAt P
  obtain ⟨a,b,-,-⟩ := count_bounds l u
  have spec (i) (hi : i < 2097154) :
      (markAt P i).Prime ∧ 2^16 < markAt P i ∧ markAt P i < 2^27 := by
    rw [mark_eq P i hi]
    exact h.1 _
  have h16 (i) (hi : i < count t) : 16 ≤ w i := by
    simpa [w] using weight_lower (spec i (by omega)).2.1
  have h25 (i) (hi : i < 600000) : w i ≤ 25 := by
    have hu := h.2.1 ⟨i,by omega⟩ hi
    unfold w
    rw [Function.comp_apply,mark_eq P i (by omega)]
    simpa using weight_upper (h.1 _).1.pos hu
  have h26 (i) (hi : i < 1100000) : w i ≤ 26 := by
    have hu := h.2.2 ⟨i,by omega⟩ hi
    unfold w
    rw [Function.comp_apply,mark_eq P i (by omega)]
    simpa using weight_upper (h.1 _).1.pos hu
  have h27 (i) (hi : i < count t) : w i ≤ 27 := by
    obtain ⟨pp,-,hp⟩ := spec i (by omega)
    simpa [w] using weight_upper pp.pos hp
  have hd : (seedBits t : ℝ) ≤ 22366 := by exact_mod_cast (schedule l u).2.2.1
  obtain ⟨j,hj,-,hlo,hhi⟩ := choose_depth l u (Nat.cast_nonneg _) hd h16 h25 h26 h27
  refine ⟨fun i => spec i (by omega),active_inj P (by omega),?_,j,hj,?_⟩
  · unfold nuOne
    change (∑ i : Fin (count t), w i.val) ≤ _
    rw [Fin.sum_univ_eq_sum_range w]
    exact (prefix_bounds a h16 h25 h26 h27).2
  · rw [depth_sum hj.le (markAt P)]
    exact ⟨hlo,hhi⟩

end EveryGenus37
