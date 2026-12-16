import Density.QGroup
import Density.QParameter
import Density.MarkedNorm
import Density.ExtraLevel
import Density.FromCover

open NumberField Module MeasureTheory
open scoped NumberField MatrixGroups UpperHalfPlane
namespace Density

/-- The outstanding arithmetic area bound for a specific integral order.
The group consists of all integral quaternions of norm one with i² = −1,
j² = b. Its action is the explicit real matrix map from QSplit.lean. -/
def OrderCoverInput : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E], Even (finrank ℚ E) →
    (discr E).natAbs ≤ 2^(C*finrank ℚ E) →
    ∀ (σ : E →+* ℂ) (b : 𝓞 E) (s : Quat.Signature σ (-1) b),
      ((Ideal.span {b}).absNorm:ℝ) ≤ 2^(finrank ℚ E) * Real.sqrt (discr E).natAbs →
      ∃ K : Set ℍ, IsCompact K ∧ (∀ z : ℍ, ∃ x, s.action x • z ∈ K) ∧
        (volume K).toReal ≤ (2:ℝ)^(coverBits * finrank ℚ E)

def OrderControlInput : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E], Even (finrank ℚ E) →
    (discr E).natAbs ≤ 2^(C*finrank ℚ E) →
    ∀ (σ : E →+* ℂ) (b : 𝓞 E) (s : Quat.Signature σ (-1) b),
      ((Ideal.span {b}).absNorm:ℝ) ≤ 2^(finrank ℚ E) * Real.sqrt (discr E).natAbs →
      ∃ (K : Set ℍ) (hc : IsCompact K) (ho : ∀ z : ℍ, ∃ x, s.action x • z ∈ K),
        AreaControl (s.group K hc ho)

theorem OrderCoverInput.control (h : OrderCoverInput) : OrderControlInput := by
  intro E _ _ _ he hd σ b s hb
  obtain ⟨K,hc,ho,ha⟩ := h E he hd σ b s hb
  exact ⟨K,hc,ho,s.control_of_region K hc ho ha⟩

variable {E k : Type} [Field E] [NumberField E] [Field k] [NumberField k] [Algebra k E]

theorem extra_budget (hδ : (discr E).natAbs ≤ 2^(C*finrank ℚ E)) :
    (2:ℝ)^(finrank ℚ E) * Real.sqrt (discr E).natAbs ≤ (2:ℝ)^(300000 * finrank ℚ E) := by
  have hd : (1:ℝ) ≤ (discr E).natAbs := by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero E)
  have h : Real.sqrt (discr E).natAbs ≤ (2:ℝ)^(C*finrank ℚ E) :=
    (show Real.sqrt (discr E).natAbs ≤ (discr E).natAbs from
      (Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith⟩).trans (by exact_mod_cast hδ)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold C; omega)

theorem Layout.class_coprime {D : ℕ} {v : Layout k E D} {m : 𝓞 E} (h : v.Fits m) :
    IsCoprime m (2*(D:𝓞 E)^2) := by
  apply IsCoprime.mul_right _ h.coprime.pow_right
  obtain ⟨u,hu⟩ := h.odd
  exact ⟨1,-u,by linear_combination hu⟩

set_option maxRecDepth 4096 in
theorem density_from_control (tower : RealTowerInput) (lattice : OrderControlInput)
    (topology : SurfaceAreaInput) : DensityTheorem := by
  obtain ⟨a,s,k,kf,kn,T,hk,stages⟩ := split_stages_of_real_tower tower
  apply density_of_measured
  intro t
  obtain ⟨E,ef,en,ea,ht,hg,hn,he,_,hδ,hs,H,_,hc,hm,_⟩ := stages t
  obtain ⟨v,hv⟩ := layout_for_stage s H hk hs hc hm
  obtain ⟨m₀,h₀⟩ := v.choose_class
  have hdeg : 2 ≤ finrank ℚ E := by obtain ⟨_,_⟩ := he; omega
  obtain ⟨σ⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (E →+* ℂ) by rw [Embeddings.card]; omega)
  obtain ⟨b,sig,hb⟩ := Quat.parameter σ hdeg
  obtain ⟨K,hK,ho,harea⟩ := lattice E he hδ σ b sig hb
  have hne : b ≠ 0 := fun h => sig.split.ne' (by rw [h,map_zero])
  obtain ⟨m,hd,hmb,hl⟩ := valid_avoiding s hδ b hne (hb.trans (extra_budget hδ)) m₀
    (Layout.class_coprime (h₀ m₀ (by rw [sub_self]; exact dvd_zero _))) σ
  have h := h₀ m hd
  obtain ⟨u,w,hw⟩ := h.binary_norm hl.nonzero hmb
  have red := sig.reduction K hK ho (levelIdeal s.level m) hw
  exact ⟨_,hn,measured_of_squares topology (sig.group K hK ho) harea red hk.2.1 hv h hl hc hm⟩

theorem density_from_order (tower : RealTowerInput) (lattice : OrderCoverInput)
    (topology : SurfaceAreaInput) : DensityTheorem :=
  density_from_control tower lattice.control topology

theorem density_from_ranks_order (ranks : Tower.RankInput) (lattice : OrderCoverInput)
    (topology : SurfaceAreaInput) : DensityTheorem :=
  density_from_order (Tower.tower_of_ranks ranks) lattice topology

end Density
