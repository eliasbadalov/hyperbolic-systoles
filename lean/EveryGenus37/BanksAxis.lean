import EveryGenus37.ConformalBanks
import EveryGenus37.BanksHalf

/-! Longitudinal coordinates in the ordinary disk over a seam and in
the square-root disk over either endpoint. -/

open Set Metric
open scoped UpperHalfPlane
noncomputable section
namespace EveryGenus37.Banks
open Slit Conformal

def tip (L : ℝ) (b : Bool) := if b then L / 2 else 0

def axisTime (t : ℝ) (b : Bool) (u : ℂ) : ℝ :=
  t + Real.log ((1 + (turn b u).re) / (1 - (turn b u).re))

def nearCenter (L : ℝ) (w : Frames) (t : ℝ) (b : Bool) (u : ℂ) : Prop :=
  ‖u‖ < 1 ∧ dist (diskPoint w t b u) (path w t) < L / 16

variable {L : ℝ} {b : Bool} {t : ℝ} {u z : ℂ} {w : Frames}

theorem tip_mem (hL : 0 < L) (b : Bool) : tip L b ∈ Icc 0 (L / 2) := by
  cases b <;> simp [tip] <;> linarith

theorem axis_eq (hu : ‖u‖ < 1) (hi : u.im = 0) :
    diskPoint w t b u = path w (axisTime t b u) :=
  diskPoint_axis w t b hu hi

theorem axis_bound (h : nearCenter L w t b u) (hi : u.im = 0) :
    |axisTime t b u - t| < L / 16 := by
  have hd := h.2
  rwa [axis_eq h.1 hi, path_isometry,Real.dist_eq] at hd

theorem axis_eq_iff (h : ‖u‖ < 1) {s : ℝ} :
    diskPoint w t b u = path w s ↔ u.im = 0 ∧ axisTime t b u = s := by
  constructor
  · intro he
    have hi : u.im = 0 := (diskPoint_re_zero w t b h).mp
      (by rw [he,path,inv_smul_smul]; rfl)
    exact ⟨hi,(Isometry.of_dist_eq (path_isometry w)).injective ((axis_eq h hi).symm.trans he)⟩
  · rintro ⟨hi,rfl⟩
    exact axis_eq h hi

theorem axis_pos (hu : ‖u‖ < 1) (hp : 0 < (turn b u).re) :
    t < axisTime t b u := by
  have h : (turn b u).re < 1 :=
    (Complex.re_le_norm _).trans_lt ((norm_turn b u).trans_lt hu)
  exact lt_add_of_pos_right _ (Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith)))

theorem axis_neg (hu : ‖u‖ < 1) (hp : (turn b u).re < 0) :
    axisTime t b u < t := by
  have h : -1 < (turn b u).re :=
    (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt ((norm_turn b u).trans_lt hu))).1
  exact add_lt_of_neg_right _ (Real.log_neg (div_pos (by linarith) (by linarith))
    ((div_lt_one (by linarith)).mpr (by linarith)))

theorem axis_zero (t : ℝ) (b : Bool) : axisTime t b 0 = t := by
  simp [axisTime, turn]

theorem tip_forward (hL : 0 < L) (h : nearCenter L w (tip L b) b u)
    (hi : u.im = 0) (hr : 0 < u.re) : axisTime (tip L b) b u ∈ Ioo 0 (L/2) := by
  have e := abs_lt.mp (axis_bound h hi)
  cases b
  · have hp := axis_pos (t := tip L false) (b := false) h.1 (by simpa [turn] using hr)
    change 0 < _ at hp
    exact ⟨hp,by simp only [tip, Bool.false_eq_true, ite_false] at e ⊢; linarith⟩
  · have hp := axis_neg (t := tip L true) (b := true) h.1 (by simpa [turn] using hr)
    change _ < L/2 at hp
    exact ⟨by simp only [tip, ite_true] at e ⊢; linarith, hp⟩

theorem tip_backward (hu : ‖u‖ < 1) (hr : u.re < 0) :
    axisTime (tip L b) b u ∉ Icc 0 (L/2) := by
  intro h
  cases b
  · exact not_lt.mpr h.1 (axis_neg (t := tip L false) (b := false) hu (by simpa [turn] using hr))
  · exact not_lt.mpr h.2 (axis_pos (t := tip L true) (b := true) hu (by simpa [turn] using hr))

theorem square_on_slit (hL : 0 < L) (h : nearCenter L w (tip L b) b (z ^ 2)) :
    (∃ s ∈ Icc 0 (L/2), diskPoint w (tip L b) b (z ^ 2) = path w s) ↔ z.im = 0 := by
  constructor
  · rintro ⟨s,hs,he⟩
    obtain ⟨hi,rfl⟩ := (axis_eq_iff h.1).mp he
    by_contra hn
    have hz : z.re = 0 := by
      rw [sq, Complex.mul_im, mul_comm z.im, ← two_mul, mul_eq_zero] at hi
      exact (mul_eq_zero.mp (hi.resolve_left (by norm_num))).resolve_right hn
    have hr : (z ^ 2).re < 0 := by
      rw [sq,Complex.mul_re,hz,zero_mul,zero_sub]
      exact neg_neg_of_pos (mul_self_pos.mpr hn)
    exact tip_backward h.1 hr hs
  · intro hi
    by_cases hz : z.re = 0
    · have hz' : z = 0 := Complex.ext hz hi
      exact ⟨_,tip_mem hL b,by rw [hz', zero_pow (by decide : (2 : ℕ) ≠ 0), diskPoint_zero]⟩
    have him : (z ^ 2).im = 0 := by simp [sq, Complex.mul_im, hi]
    have hr : 0 < (z ^ 2).re := by
      simpa only [sq,Complex.mul_re,hi,zero_mul,sub_zero] using mul_self_pos.mpr hz
    exact ⟨_, Ioo_subset_Icc_self (tip_forward hL h him hr), axis_eq h.1 him⟩

/-- At the nonpositive end of the square-axis, both choices of sector
give the same doubled coordinate even if the endpoint itself is included. -/
theorem negative_axis (hL : 0 < L) (hu : ‖z ^ 2‖ < 1) (hr : z.re = 0) :
    let c := param w L (diskPoint w (tip L b) b (z ^ 2))
    signed L b c = signed L (!b) c := by
  intro c
  have hi : (z ^ 2).im = 0 := by simp [sq, Complex.mul_im, hr]
  have he : axisTime (tip L b) b (z ^ 2) ≤ 0 ∨ L/2 ≤ axisTime (tip L b) b (z ^ 2) := by
    by_cases h : z.im = 0
    · have hz : z = 0 := Complex.ext hr h
      rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), axis_zero]
      cases b
      · exact Or.inl le_rfl
      · exact Or.inr le_rfl
    have hneg : (z ^ 2).re < 0 := by
      rw [sq,Complex.mul_re,hr,zero_mul,zero_sub]
      exact neg_neg_of_pos (mul_self_pos.mpr h)
    by_contra! hn
    exact tip_backward hu hneg ⟨hn.1.le, hn.2.le⟩
  have hc : (c : AddCircle L) = -(c : AddCircle L) := by
    unfold c
    rw [axis_eq hu hi]
    exact before_after w hL he
  cases b
  · exact hc.symm
  · exact hc

def tipAngle (L : ℝ) (b : Bool) (z : ℂ) : AddCircle L :=
  signed L (if 0 ≤ z.re then b else !b) (axisTime (tip L b) b (z ^ 2))

theorem tip_coincidence (L : ℝ) (b : Bool) :
    (tip L b : AddCircle L) = -(tip L b : AddCircle L) := by
  cases b
  · simp [tip]
  · change ((L/2 : ℝ) : AddCircle L) = -((L/2 : ℝ) : AddCircle L)
    rw [eq_neg_iff_add_eq_zero, ← AddCircle.coe_add, add_halves, AddCircle.coe_period]

theorem tipAngle_zero (L : ℝ) (b : Bool) : tipAngle L b 0 = (tip L b : AddCircle L) := by
  rw [tipAngle, zero_pow (by decide : (2 : ℕ) ≠ 0), axis_zero,
    Complex.zero_re, ite_eq_left le_rfl]
  cases b
  · exact (tip_coincidence L false).symm
  · rfl

theorem tipAngle_neg (L : ℝ) (b : Bool) (z : ℂ) (hi : z.im = 0) :
    tipAngle L b (-z) = -tipAngle L b z := by
  rcases lt_trichotomy z.re 0 with h | h | h
  · rw [tipAngle, tipAngle, neg_sq, Complex.neg_re, ite_eq_left (neg_nonneg.mpr h.le),
      ite_eq_right (not_le.mpr h), signed_neg, neg_neg]
  · have hz : z = 0 := Complex.ext h hi
    rw [hz,neg_zero,tipAngle_zero]
    exact tip_coincidence L b
  · rw [tipAngle,tipAngle,neg_sq,Complex.neg_re,ite_eq_right (not_le.mpr (neg_neg_of_pos h)),
      ite_eq_left h.le,signed_neg]

theorem positive_axis (hL : 0 < L) (h : nearCenter L w (tip L b) b (z ^ 2))
    (hi : z.im = 0) : axisTime (tip L b) b (z ^ 2) ∈ Icc 0 (L/2) := by
  obtain ⟨s,hs,he⟩ := (square_on_slit hL h).mpr hi
  exact ((axis_eq_iff h.1).mp he).2.symm ▸ hs

theorem tipAngle_norm (hL : 0 < L) (h : nearCenter L w (tip L b) b (z ^ 2))
    (hi : z.im = 0) : ‖tipAngle L b z‖ = axisTime (tip L b) b (z ^ 2) :=
  signed_norm hL _ (positive_axis hL h hi)

theorem tipAngle_fixed (hL : 0 < L) (h : nearCenter L w (tip L b) b (z ^ 2))
    (hi : z.im = 0) (he : tipAngle L b z = -tipAngle L b z) : z = 0 := by
  let : Fact (0 < L) := ⟨hL⟩
  by_cases hz : z.re = 0
  · exact Complex.ext hz hi
  have him : (z ^ 2).im = 0 := by simp [sq,Complex.mul_im,hi]
  have hr : 0 < (z ^ 2).re := by
    simpa only [sq,Complex.mul_re,hi,zero_mul,sub_zero] using mul_self_pos.mpr hz
  let s := axisTime (tip L b) b (z ^ 2)
  have hs : 0 < s ∧ s < L/2 := tip_forward hL h him hr
  have hne : (s : AddCircle L) ≠ -(s : AddCircle L) := by
    rw [Ne,eq_neg_iff_add_eq_zero,← AddCircle.coe_add,
      AddCircle.coe_eq_zero_iff_of_mem_Ico (show s + s ∈ Ico 0 L from ⟨by linarith,by linarith⟩)]
    linarith
  have hn (c : Bool) : signed L c s ≠ -signed L c s := by
    cases c
    · change -(s : AddCircle L) ≠ - -(s : AddCircle L)
      rw [neg_neg]
      exact Ne.symm hne
    · exact hne
  exact (hn _ he).elim

theorem tipAngle_injective (hL : 0 < L) {v : ℂ} {w' : Frames}
    (h : nearCenter L w (tip L b) b (z ^ 2))
    (h' : nearCenter L w' (tip L b) b (v ^ 2))
    (hi : z.im = 0) (hi' : v.im = 0) (he : tipAngle L b z = tipAngle L b v) : z = v := by
  have ht := congrArg (fun u : AddCircle L => ‖u‖) he
  rw [tipAngle_norm hL h hi,tipAngle_norm hL h' hi'] at ht
  have hh : z ^ 2 = v ^ 2 := by
    apply diskPoint_inj w (tip L b) b
      (by simpa only [mem_ball, dist_zero_right] using h.1)
      (by simpa only [mem_ball, dist_zero_right] using h'.1)
    rw [axis_eq h.1 (by simp [sq,Complex.mul_im,hi]),
      axis_eq h'.1 (by simp [sq,Complex.mul_im,hi']),ht]
  rcases eq_or_eq_neg_of_sq_eq_sq z v hh with e|e
  · exact e
  · rw [e,tipAngle_neg L b v hi'] at he
    rw [e,tipAngle_fixed hL h' hi' he.symm,neg_zero]

end EveryGenus37.Banks
