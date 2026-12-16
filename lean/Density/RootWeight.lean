import Density.Zeta

open Finset
noncomputable section
namespace Density.Average

def root (x : ℝ) := x ^ ((1:ℝ)/25)

theorem root_pos {x : ℝ} (h : 0 < x) : 0 < root x := Real.rpow_pos_of_pos h _

theorem root_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ root x := Real.rpow_nonneg h _

theorem root_pow {x : ℝ} (h : 0 ≤ x) : root x ^ 25 = x := by
  rw [root,← Real.rpow_mul_natCast h]
  norm_num

theorem root_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : root (x*y) = root x * root y :=
  Real.mul_rpow hx hy

theorem root_one : root 1 = 1 := Real.one_rpow _

theorem root_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : root x ≤ root y :=
  Real.rpow_le_rpow hx h (by norm_num)

theorem root_step {x : ℝ} (hx : 0 < x) :
    1 / ((x+1)*root (x+1)) ≤ 25/root x - 25/root (x+1) := by
  have hp := root_pos hx
  have hy : 0 < x+1 := by positivity
  have hq := root_pos hy
  have hh := one_add_mul_le_pow
    (show -2 ≤ root x / root (x+1) - 1 by linarith [div_pos hp hq]) 25
  rw [add_sub_cancel,div_pow,root_pow hx.le,root_pow hy.le] at hh
  norm_num at hh
  have he : root x ≤ root (x+1) := root_mono hx.le (by linarith)
  field_simp at hh ⊢
  linarith

def term (n : ℕ) := 1 / ((n:ℝ) * root n)

theorem term_nonneg (n : ℕ) : 0 ≤ term n := by unfold term root; positivity

theorem term_mul (m n : ℕ) : term (m*n) = term m * term n := by
  rw [term,term,term,Nat.cast_mul,root_mul (by positivity) (by positivity)]
  simp only [one_div,mul_inv]
  ring

theorem partial_term (n : ℕ) : ∑ m ∈ range (n+2), term m ≤ 26 - 25/root (n+1) := by
  induction n with
  | zero => norm_num [sum_range_succ,term,root_one]
  | succ n ih =>
    rw [sum_range_succ]
    apply (add_le_add_left ih _).trans
    unfold term
    push_cast
    rw [show (n:ℝ)+2 = n+1+1 by ring]
    linarith only [root_step (show (0:ℝ) < n+1 by positivity)]

theorem term_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    term (∏ i ∈ s, f i) = ∏ i ∈ s, term (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [term,root_one]
  | insert i s hi ih => rw [prod_insert hi,prod_insert hi,term_mul,ih]

open NumberField Module UniqueFactorizationMonoid
open scoped NumberField Classical
variable {E : Type} [Field E] [NumberField E]

theorem thin_zeta (s : Finset (Ideal (𝓞 E))) (h : ∀ I ∈ s, I ≠ ⊥) :
    ∑ I ∈ s, term I.absNorm ≤ 26^finrank ℚ E := by
  let code (I : Ideal (𝓞 E)) := Zeta.coords (normalizedFactors I)
  have hi : Set.InjOn code (s : Set (Ideal (𝓞 E))) := by
    intro I hI J hJ he
    have hx := congrArg Multiset.prod (Zeta.coords_inj (Zeta.max_factors I)
      (Zeta.max_factors J) he)
    rwa [Ideal.prod_normalizedFactors_eq_self (h I hI),
      Ideal.prod_normalizedFactors_eq_self (h J hJ)] at hx
  have hp (I : Ideal (𝓞 E)) (hI : I ∈ s) : ∏ i, code I i = I.absNorm := by
    rw [Zeta.coords_prod, Ideal.prod_normalizedFactors_eq_self (h I hI)]
  let B := s.sup fun x => univ.sup (code x)
  let t := Fintype.piFinset (fun _ : Fin (finrank ℚ E) => range (B+2))
  have hs : s.image code ⊆ t := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_
    have he : code x i ≤ B := (le_sup (f := code x) (mem_univ i)).trans
      (le_sup (f := fun x => univ.sup (code x)) hx)
    omega
  calc
    _ = ∑ v ∈ s.image code, ∏ i, term (v i) := by
      rw [sum_image hi]
      exact sum_congr rfl fun I hI => by rw [← hp I hI,term_prod]
    _ ≤ ∑ v ∈ t, ∏ i, term (v i) := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
      prod_nonneg fun _ _ => term_nonneg _
    _ = (∑ i ∈ range (B+2), term i)^finrank ℚ E := (sum_pow' _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => term_nonneg _)
      ((partial_term B).trans (sub_le_self _ (by unfold root; positivity))) _

end Density.Average
