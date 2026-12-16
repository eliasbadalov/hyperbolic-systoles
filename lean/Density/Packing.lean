import Density.Box
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp

open Finset
open scoped Classical
namespace Density.Box

variable {ι α : Type*} [Fintype ι] [Nonempty ι]

/-- The strip bound at one multi-index. The assumption on the distance
from zero is needed to absorb the extra strip from rounding. -/
theorem count (s : Finset α) (x : α → ι → ℝ) (w : ι → ℝ) (H : ℝ) (hH : 0 < H)
    (hw : ∀ i, 0 < w i) (hu : ∀ a ∈ s, ∀ i, |x a i| ≤ w i)
    (hz : ∀ a ∈ s, H ≤ ∏ i, |x a i|)
    (hs : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → H ≤ ∏ i, |x a i - x b i|) :
    (s.card:ℝ) * H ≤ 2 * ∏ i, (2*w i) := by
  let V := ∏ i, (2*w i)
  have hV : 0 < V := prod_pos fun i _ => by have := hw i; positivity
  rcases s.eq_empty_or_nonempty with rfl|⟨u,hu'⟩
  · simp only [card_empty,Nat.cast_zero,zero_mul]
    exact (mul_pos (by norm_num) hV).le
  have hHV : H ≤ V := (hz u hu').trans <| prod_le_prod₀
    (fun _ _ => abs_nonneg _) fun i _ => (hu u hu' i).trans (by linarith [hw i])
  let m := ⌊V/H⌋₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hlow : V < (m:ℝ)*H := by
    simpa only [m,Nat.cast_add,Nat.cast_one] using
      (div_lt_iff₀ hH).mp (Nat.lt_floor_add_one (V/H))
  have hhigh : (m:ℝ)*H ≤ 2*V := by
    have h := (le_div_iff₀ hH).mp (Nat.floor_le (show 0 ≤ V/H by positivity))
    unfold m
    push_cast
    linarith
  let i := Classical.arbitrary ι
  have hi := hw i
  suffices h : s.card ≤ m from (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hH.le).trans hhigh
  apply strip_packing s (fun a => x a i) (-(w i)) (2*w i) (by positivity) m hm
  · intro a ha
    have h := abs_le.mp (hu a ha i)
    constructor <;> linarith
  intro a ha b hb hne
  by_contra! h
  apply hlow.not_ge
  apply (mul_le_mul_of_nonneg_left (hs a ha b hb hne) hm'.le).trans
  unfold V
  rw [← mul_prod_erase univ (fun j => |x a j - x b j|) (mem_univ i),
      ← mul_prod_erase univ (fun j => 2*w j) (mem_univ i), ← mul_assoc]
  refine mul_le_mul ?_ (prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_)
    (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  · rw [mul_comm]
    exact (le_div_iff₀ hm').mp h
  intro j _
  exact (abs_sub _ _).trans (by linarith [hu a ha j,hu b hb j])

/-- Each character in the difference of two unit boxes has amplitude
at most one and decays quadratically. -/
theorem band (x y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) (h : 4*x^2*y ≤ 1) :
    ∃ a : ℕ, |x| ≤ 2^a ∧ y ≤ ((2:ℝ)^a)⁻¹ ^ 2 := by
  by_cases h₀ : |x| ≤ 1
  · exact ⟨0,by simpa using h₀,by simpa using hy'⟩
  obtain ⟨a,ha,hb⟩ := exists_nat_pow_near (le_of_not_ge h₀) (by norm_num : (1:ℝ) < 2)
  refine ⟨a+1,hb.le,?_⟩
  have hsq := pow_le_pow_left₀ (by positivity) ha 2
  rw [sq_abs] at hsq
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity), pow_succ (2:ℝ) a]
  nlinarith [mul_le_mul_of_nonneg_right hsq hy]

omit [Nonempty ι] in
theorem geometric (t : Finset (ι → ℕ)) :
    ∑ a ∈ t, (∏ i, ((2:ℝ)^(a i))⁻¹) ≤ 2^Fintype.card ι := by
  let B := t.sup (fun a => univ.sup a) + 1
  have hs : t ⊆ Fintype.piFinset (fun _ : ι => range B) := by
    intro a ha
    refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (le_sup (f := a) (mem_univ i)).trans (le_sup (f := fun a => univ.sup a) ha)
  have hg : ∑ k ∈ range B, ((2:ℝ)^k)⁻¹ ≤ 2 := by
    simp only [← inv_pow]
    have he := geom_sum_mul_neg (2:ℝ)⁻¹ B
    have hpos : 0 < (2:ℝ)⁻¹ ^ B := by positivity
    linarith
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg fun _ _ => by positivity)).trans ?_
  rw [sum_prod_piFinset (range B) (fun _ : ι => fun k => ((2:ℝ)^k)⁻¹)]
  simpa only [prod_const,card_univ] using pow_le_pow_left₀
    (sum_nonneg (fun k (_ : k ∈ range B) => by positivity)) hg (Fintype.card ι)


/-- Finite subsums control the entire series, so there is no need to
construct a finite enumeration of the points in a rectangle. -/
theorem dyadic (s : Finset α) (x y : α → ι → ℝ) (H : ℝ) (hH : 0 < H)
    (hz : ∀ a ∈ s, H ≤ ∏ i, |x a i|)
    (hs : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → H ≤ ∏ i, |x a i - x b i|)
    (hy : ∀ a i, 0 ≤ y a i) (hu : ∀ a i, y a i ≤ 1)
    (hd : ∀ a i, 4*(x a i)^2*y a i ≤ 1) :
    (∑ a ∈ s, ∏ i, y a i) * H ≤ 2 * 4^Fintype.card ι := by
  choose f hf ht using fun a i => band _ _ (hy a i) (hu a i) (hd a i)
  let t := s.image f
  have hm : ∀ a ∈ s, f a ∈ t := fun a ha => mem_image_of_mem _ ha
  have hg (b : ι → ℕ) :
      (∑ a ∈ s.filter (fun a => f a = b), ∏ i, y a i) * H ≤
        2 * 2^Fintype.card ι * ∏ i, ((2:ℝ)^b i)⁻¹ := by
    let u := s.filter (fun a => f a = b)
    let w := fun i => (2:ℝ)^b i
    have hw (i) : 0 < w i := by unfold w; positivity
    have hb (a) (ha : a ∈ u) (i) : |x a i| ≤ w i ∧ y a i ≤ (w i)⁻¹ ^ 2 := by
      have he := (mem_filter.mp ha).2
      unfold w
      rw [← he]
      exact ⟨hf a i,ht a i⟩
    have hc := count u x w H hH hw (fun a ha i => (hb a ha i).1)
      (fun a ha => hz a (mem_filter.mp ha).1)
      (fun a ha c hc => hs a (mem_filter.mp ha).1 c (mem_filter.mp hc).1)
    let r := ∏ i, w i
    have hr : 0 < r := prod_pos fun i _ => hw i
    have hw' : (∏ i, (w i)⁻¹ ^ 2) = r⁻¹ ^ 2 := by rw [prod_pow,prod_inv_distrib]
    rw [prod_mul_distrib,prod_const,card_univ] at hc
    calc
      _ ≤ (∑ _a ∈ u, ∏ i, (w i)⁻¹ ^ 2) * H := by
        apply mul_le_mul_of_nonneg_right _ hH.le
        exact sum_le_sum fun a ha => prod_le_prod₀ (fun i _ => hy a i) fun i _ => (hb a ha i).2
      _ = (u.card:ℝ) * H * (r⁻¹ ^ 2) := by rw [sum_const,nsmul_eq_mul,hw']; ring
      _ ≤ 2 * (2^Fintype.card ι * r) * (r⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = _ := by
        change _ = 2 * 2^Fintype.card ι * ∏ i, (w i)⁻¹
        rw [prod_inv_distrib]
        change _ = 2 * 2^Fintype.card ι * r⁻¹
        field_simp
  rw [← sum_fiberwise_of_maps_to hm, sum_mul]
  apply (sum_le_sum (fun b _ => hg b)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (geometric t) (by positivity : (0:ℝ) ≤
    2 * 2^Fintype.card ι)).trans
  rw [mul_assoc, ← mul_pow, show (2:ℝ)*2=4 by norm_num]

end Density.Box
