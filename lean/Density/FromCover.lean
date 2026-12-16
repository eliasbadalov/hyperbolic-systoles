import Density.SmallCover
import Density.TerminalRanks
import Density.IdealBox

open NumberField Module
open scoped NumberField MatrixGroups
namespace Density

variable {E k : Type} [Field E] [NumberField E] [Field k] [NumberField k] [Algebra k E]
    {σ : E →+* ℂ} {a : ℕ} {s : Primes.Lists a} {m : 𝓞 E}
    {H : ℕ → Subgroup (E ≃ₐ[k] E)} {v : Layout k E s.level}

set_option maxRecDepth 4096 in
theorem measured_of_squares [IsGalois k E] (topology : SurfaceAreaInput)
    (o : FullGroup σ) (hK : AreaControl o)
    (red : ∃ u : o.units →* SL(2,𝓞 E ⧸ (levelIdeal s.level m)^2),
      ∀ y : o.units, Ideal.Quotient.mk _ (o.tr y) = Matrix.trace (u y).val)
    (hk : finrank ℚ k = 2) (hv : Covers s H v) (h : v.Fits m) (hl : ValidLevel σ s.level m)
    (hc : ∀ j ≤ r, Nat.card (H j) = 2^j) (hm : ∀ j < r, H j ≤ H (j+1)) :
    Nonempty (MeasuredStage (finrank ℚ E)) := by
  have : Finite (LevelRing s.level m) := level_finite hl
  obtain ⟨u,hu⟩ := red
  let f := (dropSquare (levelIdeal s.level m)).comp u
  let S := Layout.signs (RingEquiv.refl (LevelRing s.level m)) h
  let J := S.comap f
  have hcount : 4*Nat.card v.Bit = finrank ℚ E * U := by rw [v.bit_count hk,hv.count]
  have hi := signed_index_le f S _ (Layout.signs_card _ h)
  have : J.FiniteIndex := by unfold J; infer_instance
  apply measure_stage topology o hK J hi hcount hl.norm.2
  intro γ hγ
  have hne : γ.val ≠ 1 := fun he => hγ (Subtype.ext he)
  obtain ⟨y,hy,hxy⟩ := γ.prop
  have hy1 : (y.val:o.Q) ≠ 1 := by
    intro h1
    have hy' : y = 1 := Subtype.ext (Units.ext h1)
    exact hne (hxy.symm.trans (by rw [hy',map_one]))
  obtain ⟨l⟩ := square_lift (D := s.level) (m := m) (u y) (hu y)
  obtain ⟨w,hw,hp⟩ := hv.pairing h l hy
  have he : (o.tr y:E)-2 = (m:E)^2 * (w:E) := by
    have he := congrArg (algebraMap (𝓞 E) E) hw
    rw [map_sub, map_ofNat, map_mul, map_pow] at he
    exact he
  have ht : ‖σ (o.tr y)‖ = |realTrace (o.split y)| := by
    rw [o.splitTrace, Complex.norm_real, Real.norm_eq_abs]
  rw [← hxy]
  exact signed_trace s σ m H hc hm hl _ ⟨o.tr y,w,he,ht,o.definite y,hp⟩
    _ hy1 (o.characteristic y)

set_option maxRecDepth 4096 in
theorem density_of_cover (tower : RealTowerInput) (quaternion : QuaternionCoverInput)
    (topology : SurfaceAreaInput) : DensityTheorem := by
  obtain ⟨a,s,k,kf,kn,T,hk,stages⟩ := split_stages_of_real_tower tower
  apply density_of_measured
  intro b
  obtain ⟨E,ef,en,ea,ht,hg,hn,he,_,hδ,hs,H,_,hc,hm,_⟩ := stages b
  obtain ⟨v,hv⟩ := layout_for_stage s H hk hs hc hm
  obtain ⟨m₀,h₀⟩ := v.choose_class
  obtain ⟨σ,o,hK,red⟩ := quaternion E he hδ
  obtain ⟨m,hd,hl⟩ := place_level ideal_box σ hδ s m₀
  exact ⟨_,hn,measured_of_squares topology o hK.control
    (red _ hl.nonzero (h₀ m hd).odd_level) hk.2.1 hv (h₀ m hd) hl hc hm⟩

theorem density_of_ranks_cover (ranks : Tower.RankInput) (quaternion : QuaternionCoverInput)
    (topology : SurfaceAreaInput) : DensityTheorem :=
  density_of_cover (Tower.tower_of_ranks ranks) quaternion topology

end Density
