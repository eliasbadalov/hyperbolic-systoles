import EveryGenus37.OrderBudget

/-! The argument is adapted from Density.ArithmeticArea, FromAverage and
FromMass. Exponents are now functions of the actual root discriminant cap.
The conclusion bounds the area of any finite-index domain in the explicit
order. There is no surjectivity premise on congruence reduction. -/

open NumberField Module Finset MeasureTheory Density Density.Average Density.Quat
open scoped NumberField Classical UpperHalfPlane MatrixGroups ENNReal
noncomputable section
namespace EveryGenus37

variable {r : ℕ}
def OrderAverage (r : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E], Even (finrank ℚ E) →
    (discr E).natAbs ≤ 2^(r*finrank ℚ E) →
    ∀ (b : 𝓞 E), b ≠ 0 →
      ((Ideal.span {b}).absNorm:ℝ) ≤ 2^(finrank ℚ E) * Real.sqrt (discr E).natAbs →
      ∃ R : ℝ, 0 < R ∧ 2*covol b < R^(4*finrank ℚ E) ∧
        letI := (finite_normList (E := E) R).fintype
        covol b * (∑ a : normList E R, cost b (Ideal.span {a.val})) ≤
          (2:ℝ)^(orderBits r*finrank ℚ E) * (4*R^2)^finrank ℚ E

theorem mass_cost {n : ℕ} {V R S : ℝ} (hn : 0 < n) (hv : 0 < V) (hr : 0 < R)
    (hs : V*S ≤ 2^(orderBits r*n)*(4*R^2)^n) :
    32 * (4*R^2)^n * 2^n * S ≤ R^(4*n) / (2*V) * 2^((orderBits r + 12)*n) := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (4*R^2)^n * 2^n * 2^6 * (V*S) := by ring
    _ ≤ (4*R^2)^n * 2^n * 2^6 * (2^(orderBits r*n)*(4*R^2)^n) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = R^(4*n) * 2^(4*n+n+6+orderBits r*n) := by
      rw [show 4*R^2 = (2:ℝ)^2 * R^2 by ring,mul_pow,← pow_mul,← pow_mul,
        pow_add,pow_add,pow_add,show 4*n = 2*n+2*n by omega,pow_add,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (by rw [add_mul]; omega)) (by positivity)

theorem order_average : OrderAverage r := by
  intro E _ _ _ _ hd b hb hn
  obtain ⟨C₀,hC⟩ := whole_box E
  let V := covol b
  let R := max 1 (max C₀ (2*V)) + 1
  have hr : 1 ≤ R := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hr' := zero_lt_one.trans_le hr
  have hc : C₀ ≤ 4*R^2 := calc
    _ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_add_of_nonneg_right zero_le_one)
    _ ≤ _ := by nlinarith
  have hdeg := finrank_pos (R := ℚ) (M := E)
  have hv : 2*V < R^(4*finrank ℚ E) := by
    have h : 2*V < R := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt
      (lt_add_one _)
    exact h.trans_le (by simpa using pow_le_pow_right₀ hr (show 1 ≤ 4*finrank ℚ E by omega))
  refine ⟨R,hr',hv,?_⟩
  let := (finite_normList (E := E) R).fintype
  let B := Ideal.span {2*b}
  have hB : B ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero (by norm_num) hb)
  have ht := tau_bound hB
  have he : (B.absNorm:ℝ) = 2^(finrank ℚ E) * (Ideal.span {b}).absNorm := by
    unfold B
    rw [← Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul]
    have h := Ideal.absNorm_span_natCast (S := 𝓞 E) 2
    rw [RingOfIntegers.rank,Nat.cast_ofNat] at h
    rw [h,Nat.cast_pow,Nat.cast_ofNat]
  rw [he] at ht
  let D := |(embedMat E).det|
  have hp : 0 < D := abs_pos.mpr (embed_ne E)
  have hs : D^2 = ((discr E).natAbs:ℝ) := abs_embed E
  have hs' : Real.sqrt (discr E).natAbs = D := by rw [← hs,Real.sqrt_sq hp.le]
  rw [hs'] at hn
  have hmean := mean_bound b hB (fun a : normList E R => Ideal.span {a.val})
    (fun a => mt Ideal.span_singleton_eq_bot.mp a.property.1) hp.le
    (pow_nonneg (root_nonneg hp.le) 20)
    (by rw [← pow_mul,show 20*5 = (25:ℕ)*4 by decide,pow_mul,root_pow hp.le])
    (hC R hr' hc) (ideal_points hr')
  have h := cost_bound (r := r) hdeg hp (by positivity) (tau_pos hB).le (by positivity)
    (by rw [hs]; exact_mod_cast hd) hn ht hmean
  rw [hs] at h
  exact h

def OrderArea {E : Type} [Field E] [NumberField E] {σ : E →+* ℂ}
    (r : ℕ) (o : FullGroup σ) : Prop :=
  ∀ (H : Subgroup o.units) [H.FiniteIndex] (F : Set ℍ),
    IsFundamentalDomain (H.map o.split) F volume →
      volume F ≤ H.index * ENNReal.ofReal ((2:ℝ)^((orderBits r + 12) * finrank ℚ E))

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    {σ : Places E} {b : 𝓞 E} {R : ℝ}

theorem from_family [Fintype (normList E R)] (F : Family b R)
    (s : Signature σ (-1) b) {M : ℝ} (hm : 0 < M) (hr : 0 < R)
    (h : (M+1)*covol b < R^(4*finrank ℚ E))
    (hsize : F.mass σ ≤ M*(2:ℝ)^((orderBits r + 12) * finrank ℚ E))
    (K : Set ℍ) (hc : IsCompact K) (ho : ∀ z : ℍ, ∃ x, s.action x • z ∈ K) :
    OrderArea r (s.group K hc ho) := by
  intro H _ A ha
  let o := s.group K hc ho
  let : Countable o.units := o.countable
  have hv := weighted_area o.split H o.injective ha (F.sets s)
    (fun i => (compact_tile s R i.2.val).measurableSet) _ (F.hits s hm hr h)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hm).ne'
    ENNReal.ofReal_ne_top).mp
  refine hv.trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_mul hm.le]
  exact (F.area s hr).trans (ENNReal.ofReal_le_ofReal hsize)

theorem order_area (he : Even (finrank ℚ E))
    (hd : (discr E).natAbs ≤ 2^(r*finrank ℚ E))
    (s : Signature σ (-1) b)
    (hb : ((Ideal.span {b}).absNorm:ℝ) ≤ 2^(finrank ℚ E) * Real.sqrt (discr E).natAbs)
    (K : Set ℍ) (hc : IsCompact K) (ho : ∀ z : ℍ, ∃ x, s.action x • z ∈ K) :
    OrderArea r (s.group K hc ho) := by
  have hn : b ≠ 0 := fun e => s.split.ne' (by rw [e,map_zero])
  obtain ⟨R,hr,hv,ha⟩ := order_average E he hd b hn hb
  let := (finite_normList (E := E) R).fintype
  obtain ⟨F,hf⟩ := family_bound (R := R) b σ
  have hp := covol_pos hn
  have hsize := hf.trans (mass_cost (finrank_pos (R := ℚ) (M := E)) hp hr ha)
  refine from_family F s (by positivity) hr ?_ hsize K hc ho
  field_simp
  linarith

end EveryGenus37
