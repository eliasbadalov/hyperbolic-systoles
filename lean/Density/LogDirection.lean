import Density.OrbitWeight

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]
open NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
namespace Balance

def size (x : 𝓞 K) : ℝ := (Ideal.span {x}).absNorm
def n (K : Type) [Field K] [NumberField K] : ℝ := Fintype.card (InfinitePlace K)
def mean (x : 𝓞 K) := Real.log (size x) / n K
def D (x : 𝓞 K) : logSpace K := fun v => Real.log (v.val (x:K)) - mean x
def shift (u : (𝓞 K)ˣ) := logEmbedding K (Additive.ofMul u)

theorem n_one (K : Type) [Field K] [NumberField K] : 1 ≤ n K :=
  Nat.one_le_cast.mpr Fintype.card_pos

theorem n_pos (K : Type) [Field K] [NumberField K] : 0 < n K := zero_lt_one.trans_le (n_one K)

theorem size_one {x : 𝓞 K} (hx : x ≠ 0) : 1 ≤ size x :=
  Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
    (mt Ideal.span_singleton_eq_bot.mp hx)))

omit [NumberField K] in
theorem vpos {x : 𝓞 K} (hx : x ≠ 0) (v : InfinitePlace K) : 0 < v (x:K) :=
  pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx)

theorem shift_mul (u v : (𝓞 K)ˣ) : shift (u*v) = shift u + shift v :=
  map_add (logEmbedding K) _ _

variable [IsTotallyReal K]

theorem log_prod {x : 𝓞 K} (hx : x ≠ 0) :
    Real.log (size x) = ∑ v : InfinitePlace K, Real.log (v (x:K)) := by
  have h := InfinitePlace.prod_eq_abs_norm (x:K)
  simp only [(IsTotallyReal.isReal _).mult_eq_one,pow_one,← Algebra.coe_norm_int] at h
  have he : size x = ∏ v : InfinitePlace K, v (x:K) := by
    rw [h,size,Ideal.absNorm_span_singleton]
    simp
  rw [he,Real.log_prod (fun v _ => (vpos hx v).ne')]

theorem D_mul {x : 𝓞 K} (hx : x ≠ 0) (u : (𝓞 K)ˣ) :
    D (x*u.val) = D x + shift u := by
  ext v
  have he : size (x*u.val) = size x := by rw [size,size,span_unit]
  simp only [D,mean,he,shift,Pi.add_apply,logEmbedding_component,
    (IsTotallyReal.isReal _).mult_eq_one,Nat.cast_one,one_mul]
  rw [show (↑(x*u.val : 𝓞 K):K) = (x:K)*(u.val:K) from rfl,map_mul,Real.log_mul (vpos hx v.val).ne' (vpos u.ne_zero v.val).ne']
  ring

theorem dir_bound {x : 𝓞 K} (hx : x ≠ 0) {R : ℝ} (h : ‖D x‖ ≤ R) (v : InfinitePlace K) :
    |Real.log (v (x:K)) - mean x| ≤ n K * R := by
  have hr := (norm_nonneg _).trans h
  have hc (w : {v : InfinitePlace K // v ≠ w₀}) : |D x w| ≤ R :=
    (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm _ _).trans h)
  by_cases hv : v = w₀
  · subst v
    have hs : ∑ w : InfinitePlace K, (Real.log (w (x:K)) - mean x) = 0 := by
      rw [sum_sub_distrib,← log_prod hx,sum_const,card_univ,nsmul_eq_mul]
      change Real.log (size x) - n K * (Real.log (size x) / n K) = 0
      rw [mul_div_cancel₀ _ (n_pos K).ne',sub_self]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀,add_eq_zero_iff_eq_neg] at hs
    rw [hs,abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ (fun w _ => hc w)).trans ?_)
    rw [card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fintype.card_subtype_le _)) hr
  exact (hc ⟨v,hv⟩).trans (le_mul_of_one_le_left hr (n_one K))

end Balance
end Density.Norms
