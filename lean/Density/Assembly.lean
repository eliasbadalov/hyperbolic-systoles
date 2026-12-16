import Density.OrderInput
import Density.Compact

open NumberField Module
open scoped NumberField MatrixGroups UpperHalfPlane
namespace Density

variable {a : ℕ} {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E]
  [Algebra k E] {s : Primes.Lists a} {σ : E →+* ℂ} {m : 𝓞 E}
  {H : ℕ → Subgroup (E ≃ₐ[k] E)}

theorem level_finite (hv : ValidLevel σ s.level m) : Finite (LevelRing s.level m) := by
  refine (Ideal.absNorm_ne_zero_iff (levelIdeal s.level m)).mp ?_
  rw [ne_eq, Ideal.absNorm_eq_zero_iff, levelIdeal, Ideal.span_singleton_eq_bot]
  exact hv.nonzero

theorem ram_bounds (P : Ideal (𝓞 E)) (hm : P.IsMaximal) (hp : (2:𝓞 E) ∈ P) :
    2 ≤ (P.absNorm:ℝ) ∧ (P.absNorm:ℝ) ≤ (2:ℝ)^finrank ℚ E := by
  have hd : P.absNorm ∣ 2^finrank ℚ E := by
    have h : Ideal.span {((2:ℕ) : 𝓞 E)} ≤ P :=
      (Ideal.span_singleton_le_iff_mem P).mpr (by simpa)
    have hd := Ideal.absNorm_dvd_absNorm_of_le h
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hd
    exact hd
  have hu := Nat.le_of_dvd (by positivity) hd
  have hl := Nat.pos_of_dvd_of_pos hd (by positivity)
  have hn : P.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp hm.ne_top
  exact ⟨by exact_mod_cast (show 2 ≤ P.absNorm by omega), by exact_mod_cast hu⟩

theorem SignedOrder.trace_bound (o : SignedOrder s σ m H) (hv : ValidLevel σ s.level m)
    (hc : ∀ j ≤ r, Nat.card (H j) = 2^j)
    (hm : ∀ j < r, H j ≤ H (j+1))
    (γ : o.image) (hne : γ ≠ 1) :
    2 * cutoff (finrank ℚ E) < |realTrace γ| := by
  have hγ : γ.val ≠ 1 := fun he => hne (Subtype.ext he)
  obtain ⟨y, hy, hxy⟩ := γ.prop
  obtain ⟨u,he⟩ := o.local_trace y hy
  rw [← hxy]
  apply signed_trace s σ m H hc hm hv _ u (y.val:o.Q) _ he
  intro h
  have hy1 : y = 1 := Subtype.ext (Units.ext h)
  exact hγ (hxy.symm.trans (by rw [hy1, map_one]))

omit [NumberField k] in
theorem SignedOrder.compact (o : SignedOrder s σ m H) (hv : ValidLevel σ s.level m) :
    IsCompact (Set.univ : Set (MulAction.orbitRel.Quotient o.image ℍ)) := by
  let : Finite (LevelRing s.level m) := level_finite hv
  let : Finite o.R := Finite.of_injective o.identify o.identify.injective
  obtain ⟨K,hK,hc⟩ := o.compact_cover
  exact compact_subgroup_image (o.signs.comap o.reduce) o.split K hK hc

omit [NumberField k] in
theorem GenusData.bounds [IsTotallyReal E] {o : SignedOrder s σ m H} (u : GenusData o)
    (zeta : ZetaInput) (hv : ValidLevel σ s.level m)
    (hδ : (discr E).natAbs ≤ 2^(C*finrank ℚ E)) :
    Nonempty (LogVolume (finrank ℚ E) u.genus) := by
  let : Finite (LevelRing s.level m) := level_finite hv
  let : Finite o.R := Finite.of_injective o.identify o.identify.injective
  obtain ⟨hZ,hZ'⟩ := zeta E
  obtain ⟨hq,hq'⟩ := ram_bounds u.ram u.maximal u.above_two
  have hD : (1:ℝ) ≤ (discr E).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero E)
  have hi := signed_index _ o.reduce o.onto o.signs o.h o.signs_card
  have hcard : Nat.card o.R = (levelIdeal s.level m).absNorm := Nat.card_congr o.identify.toEquiv
  have hn := hv.norm
  rw [← hcard] at hn
  exact logVolume_of_index (R := o.R) hD (by exact_mod_cast hδ)
    hZ hZ' hq hq' hn.1 hn.2 o.count hi u.area

/-- Conditional only. Each argument is an unproved mathematical input. -/
theorem density_of_inputs (tower : RealTowerInput) (box : IdealBoxInput)
    (arithmetic : ArithmeticInput) (zeta : ZetaInput) : DensityTheorem := by
  obtain ⟨a,s,k,kf,kn,T,hk,stages⟩ := split_stages_of_real_tower tower
  apply density_of_groups
  intro b
  obtain ⟨E,ef,en,ea,ht,hg,hn,he,hu,hδ,hs,H,h0,hc,hm,hf⟩ := stages b
  obtain ⟨σ,m₀,build⟩ := arithmetic a s k T hk E he hu hδ hs H h0 hc hm hf
  obtain ⟨m,hd,hv⟩ := place_level box σ hδ s m₀
  obtain ⟨o,⟨u⟩⟩ := build m hd hv
  exact ⟨finrank ℚ E, u.genus, hn, u.genus_ge, u.bounds zeta hv hδ, o.image, o.compact hv,
    ⟨u.marking⟩, o.trace_bound hv hc hm⟩

end Density
