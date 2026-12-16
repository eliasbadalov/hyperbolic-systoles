import EveryGenus37.SlitFlow
import EveryGenus37.SlitWinding

/-!
The doubled bank above a single slit. The half-difference of distances to
the two tips gives a 1-Lipschitz extension of the clipped parameter along
the full supporting geodesic. Unlike a signed radial distance from one
tip, it saturates at both ends. Its two signs agree modulo L at both tips.
-/

open Set
open scoped UpperHalfPlane unitInterval ENNReal
noncomputable section
namespace EveryGenus37.Slit

def coordinate {E : Type*} [PseudoMetricSpace E] (a b z : E) :=
  (dist z a + dist a b - dist z b) / 2

theorem coordinate_short {E : Type*} [PseudoMetricSpace E] (a b z y : E) :
    dist (coordinate a b z) (coordinate a b y) ≤ dist z y := by
  rw [Real.dist_eq, abs_le]
  unfold coordinate
  obtain ⟨h₁,h₂⟩ := abs_le.mp (abs_dist_sub_le z y a)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (abs_dist_sub_le z y b)
  constructor <;> linarith

theorem coordinate_mem {E : Type*} [PseudoMetricSpace E] (a b z : E) :
    coordinate a b z ∈ Icc 0 (dist a b) := by
  unfold coordinate
  constructor <;> linarith [dist_triangle z a b, dist_triangle z b a, dist_comm a b]

def param (w : Frames) (L : ℝ) : ℍ → ℝ := coordinate (path w 0) (path w (L / 2))

theorem param_continuous (w : Frames) (L : ℝ) : Continuous (param w L) := by
  unfold param coordinate
  fun_prop

theorem param_on_line (w : Frames) {L : ℝ} (hL : 0 < L) (s : ℝ) :
    param w L (path w s) = max 0 (min (L / 2) s) := by
  unfold param coordinate
  simp only [path_isometry, Real.dist_eq, sub_zero, zero_sub, abs_neg, abs_of_pos (half_pos hL)]
  rcases le_total s 0 with h | h
  · have hs : s ≤ L / 2 := by linarith
    rw [abs_of_nonpos h, abs_of_nonpos (sub_nonpos.mpr hs), min_eq_right hs, max_eq_left h]
    ring
  rcases le_total s (L / 2) with hs | hs
  · rw [abs_of_nonneg h, abs_of_nonpos (sub_nonpos.mpr hs), min_eq_right hs, max_eq_right h]
    ring
  rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr hs), min_eq_left hs,
    max_eq_right (half_pos hL).le]
  ring

/-- The two sheets keep the two limits at each interior point of the
slit distinct. The second coordinate is the retraction to the doubled
boundary circle. Points off the complete supporting line have one sign. -/
def Cut (w : Frames) (L : ℝ) : Set (ℍ × AddCircle L) :=
  {p | (0 ≤ (w⁻¹ • p.1).re ∧ p.2 = (param w L p.1 : AddCircle L)) ∨
       ((w⁻¹ • p.1).re ≤ 0 ∧ p.2 = -(param w L p.1 : AddCircle L))}

theorem before_after (w : Frames) {L s : ℝ} (hL : 0 < L) (hs : s ≤ 0 ∨ L / 2 ≤ s) :
    (param w L (path w s) : AddCircle L) = -(param w L (path w s) : AddCircle L) := by
  rw [param_on_line w hL]
  rcases hs with h | h
  · rw [max_eq_left ((min_le_right _ _).trans h), AddCircle.coe_zero, neg_zero]
  rw [min_eq_left h, max_eq_right (half_pos hL).le, eq_neg_iff_add_eq_zero,
    ← AddCircle.coe_add, add_halves, AddCircle.coe_period]

theorem circle_cases {L : ℝ} (hL : 0 < L) (q : AddCircle L) :
    q = (‖q‖ : AddCircle L) ∨ q = -(‖q‖ : AddCircle L) := by
  let : Fact (0 < L) := ⟨hL⟩
  obtain ⟨t, ht, rfl⟩ : q ∈ ((↑) : ℝ → AddCircle L) '' Icc (-(L / 2)) (-(L / 2) + L) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact mem_univ _
  have ha : |t| ≤ |L| / 2 := by rw [abs_of_pos hL, abs_le]; exact ⟨ht.1, by linarith [ht.2]⟩
  rw [(AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr ha]
  rcases le_total 0 t with h | h
  · exact Or.inl (by rw [abs_of_nonneg h])
  · exact Or.inr (by rw [abs_of_nonpos h, AddCircle.coe_neg, neg_neg])

def bank (w : Frames) {L : ℝ} (hL : 0 < L) (q : AddCircle L) : Cut w L :=
  ⟨(path w ‖q‖, q), by
    have hb : ‖q‖ ≤ L / 2 := by
      simpa only [abs_of_pos hL] using AddCircle.norm_le_half_period L (x := q) hL.ne'
    have hp : param w L (path w ‖q‖) = ‖q‖ := by
      rw [param_on_line w hL, min_eq_right hb, max_eq_right (norm_nonneg _)]
    have hz : (w⁻¹ • path w ‖q‖).re = 0 := by rw [path, inv_smul_smul]; rfl
    rcases circle_cases hL q with h | h
    · exact Or.inl ⟨hz.ge, h.trans (congrArg ((↑) : ℝ → AddCircle L) hp.symm)⟩
    · exact Or.inr ⟨hz.le, by change q = -(param w L (path w ‖q‖) : AddCircle L); rw [hp]; exact h⟩⟩

def retract {w : Frames} {L : ℝ} (p : Cut w L) : AddCircle L := p.val.2

theorem retract_continuous {w : Frames} {L : ℝ} : Continuous (retract (w := w) (L := L)) :=
  continuous_snd.comp continuous_subtype_val

theorem bank_continuous (w : Frames) {L : ℝ} (hL : 0 < L) : Continuous (bank w hL) := by
  have hp : Continuous (path w) :=
    (Isometry.of_dist_eq (path_isometry w)).continuous
  exact ((hp.comp continuous_norm).prodMk continuous_id).subtype_mk _

theorem retract_bank (w : Frames) {L : ℝ} (hL : 0 < L) (q : AddCircle L) :
    retract (bank w hL q) = q := rfl

theorem cut_lift_cost {w : Frames} {L : ℝ} (hL : 0 < L) {c : I → Cut w L}
    (hc : Continuous c) {w₀ : ℝ} (h₀ : retract (c 0) = (w₀ : AddCircle L)) :
    ∃ u : I → ℝ, Continuous u ∧ u 0 = w₀ ∧ (∀ t, (u t : AddCircle L) = retract (c t)) ∧
      edist (u 0) (u 1) ≤ eVariationOn (fun t => (c t).val.1) univ := by
  have hx := continuous_fst.comp (continuous_subtype_val.comp hc)
  refine lift_with_cost hL (retract_continuous.comp hc) ((param_continuous w L).comp hx)
    ?_ (fun _ _ => coordinate_short _ _ _ _) h₀
  intro t
  exact (c t).property.imp And.right And.right

end EveryGenus37.Slit

