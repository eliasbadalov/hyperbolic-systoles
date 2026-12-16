import Density.Unsigned

open NumberField Module MeasureTheory
open scoped NumberField MatrixGroups UpperHalfPlane ENNReal
namespace Density

theorem genus_from_area (topology : SurfaceAreaInput) {G : Type} [Group G] [Countable G]
    (f : G →* SL(2,ℝ)) (hi : Function.Injective f) (hn : ∃ y, f y = -1)
    {F : Set ℍ} (hf : IsFundamentalDomain (projective f).range F volume)
    {V : ℝ} (hF : (volume F).toReal = 8 * Real.pi * V)
    (H : Subgroup G) [H.FiniteIndex]
    (hc : IsCompact (Set.univ : Set (MulAction.orbitRel.Quotient (H.map f) ℍ)))
    {n : ℕ} (hpos : 0 < n)
    (ht : ∀ γ : H.map f, γ ≠ 1 → 2 * cutoff n < |realTrace γ|) :
    ∃ g : ℕ, 2 ≤ g ∧ Nonempty (H.map f ≃* SurfaceGroup g) ∧
      (g:ℝ) - 1 = V * H.index := by
  have hp : 0 < (L:ℝ) * scale n := mul_pos (by rw [L_eq]; norm_num) (scale_pos hpos)
  obtain ⟨g,A,hg,hm,ha,ha'⟩ := topology (H.map f) hc
    ⟨_,hp,fun γ hγ z => displacement_of_trace γ z _ (ht γ hγ)⟩
  have he := congrArg ENNReal.toReal (area_index f hi (projective_two f hi hn) hf H ha)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ha', hF,
    ENNReal.toReal_natCast] at he
  refine ⟨g,hg,hm,?_⟩
  apply mul_left_cancel₀ (show 8 * Real.pi ≠ 0 by positivity)
  linear_combination he

variable {E k : Type} [Field E] [NumberField E] [Field k] [NumberField k] [Algebra k E]
  {a : ℕ} {s : Primes.Lists a} {H : ℕ → Subgroup (E ≃ₐ[k] E)}
  {v : Layout k E s.level} {σ : E →+* ℂ} {m : 𝓞 E}

set_option maxRecDepth 4096 in
noncomputable def FullReduction.signedOrder [IsGalois k E] {o : FullGroup σ}
    (u : FullReduction o s.level m) (hk : finrank ℚ k = 2) (hc : Covers s H v)
    (h : v.Fits m) : SignedOrder s σ m H where
  Q := o.Q
  dimension := o.dimension
  units := o.units
  split := o.split
  R := u.R
  identify := u.identify
  reduce := u.reduce
  onto := u.onto
  signs := Layout.signs u.identify h
  h := Nat.card v.Bit
  count := by rw [v.bit_count hk,hc.count]
  signs_card := Layout.signs_card _ _
  compact_cover := o.compact_cover
  local_trace y hy := by
    obtain ⟨l⟩ := u.lift y
    obtain ⟨w,hw,hp⟩ := hc.pairing h l hy
    have he : (o.tr y:E)-2 = (m:E)^2 * (w:E) := by
      have he := congrArg (algebraMap (𝓞 E) E) hw
      rw [map_sub, map_ofNat, map_mul, map_pow] at he
      exact he
    have ht : ‖σ (o.tr y)‖ = |realTrace (o.split y)| := by
      rw [o.splitTrace, Complex.norm_real, Real.norm_eq_abs]
    exact ⟨⟨o.tr y,w,he,ht,o.definite y,hp⟩,o.characteristic y⟩

set_option maxRecDepth 4096 in
theorem arithmetic_of_unsigned (quaternions : QuaternionInput)
    (topology : SurfaceAreaInput) : ArithmeticInput := by
  intro a s k kf kn T hk E ef en ea et eg he _ _ hs H _ hc hm _
  obtain ⟨v,hv⟩ := layout_for_stage s H hk hs hc hm
  obtain ⟨m₀,h₀⟩ := v.choose_class
  obtain ⟨σ,o,⟨area⟩,reduce⟩ := quaternions E he
  refine ⟨σ,m₀,fun m hd hlevel => ?_⟩
  have h := h₀ m hd
  obtain ⟨u⟩ := reduce s.level m hlevel.nonzero h.odd_level
  let w := u.signedOrder hk.2.1 hv h
  let : Finite (LevelRing s.level m) := level_finite hlevel
  let : Finite u.R := Finite.of_injective u.identify u.identify.injective
  let H' : Subgroup o.units := (Layout.signs u.identify h).comap u.reduce
  let : H'.FiniteIndex := by unfold H'; infer_instance
  let : Countable o.units := o.countable
  obtain ⟨g,hg,⟨mark⟩,harea⟩ := genus_from_area topology o.split o.injective o.minus
    area.domain area.area H' (w.compact hlevel) (finrank_pos (R := ℚ) (M := E))
    (w.trace_bound hlevel hc hm)
  exact ⟨w,⟨⟨area.ram,area.maximal,area.above_two,g,hg,mark,harea⟩⟩⟩

/-- No hypothesis about signs, signed index, signed trace congruences,
the zeta bound or prime supply remains. This is still conditional. -/
theorem density_of_unsigned (tower : RealTowerInput) (box : IdealBoxInput)
    (quaternions : QuaternionInput) (topology : SurfaceAreaInput) : DensityTheorem :=
  density_of_three_inputs tower box (arithmetic_of_unsigned quaternions topology)

end Density
