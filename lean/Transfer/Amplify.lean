import Transfer.Orbit
import Transfer.Narrow

open Density NumberField Module
open scoped NumberField MatrixGroups
namespace Transfer

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E]
    [Algebra k E] {a : ℕ}

theorem all_small (σ : E →+* ℂ) (x z N : E) {t : ℝ} (ht : 1 ≤ t)
    (he : z*N^2 = x-2) (h₁ : t * ((2:ℝ)^floorBits)^2 ≤ ‖σ N‖^2)
    (h₂ : ∀ φ : E →+* ℂ, φ ≠ σ → (2:ℝ)^floorBits ≤ ‖φ N‖ ∧ ‖φ x‖ ≤ 2)
    (hx : ‖σ x‖ ≤ 2*t) : house z ≤ orbitBound := by
  apply (canonicalEmbedding.norm_le_iff _ _).mpr
  intro φ
  have he' := congrArg φ he
  rw [map_mul,map_pow,map_sub,map_ofNat] at he'
  by_cases hφ : φ = σ
  · subst φ
    exact orbit_coordinate _ _ _ _ ht he' hx h₁
  · obtain ⟨hN,hu⟩ := h₂ φ hφ
    exact orbit_coordinate _ _ _ 1 le_rfl he' (by simpa using hu)
      (by rw [one_mul]; exact pow_le_pow_left₀ (by positivity) hN _)

/-- The original signed level can be common to the entire family.
Impose a second scalar congruence, with size and trace cutoff varying
independently of the original schedule. -/
theorem amplified_trace [IsGalois k E] [IsTotallyReal E]
    (hk : finrank ℚ k = 2) {Q : Type} [DivisionRing Q] [Algebra E Q]
    (s : Primes.Lists a) (σ : E →+* ℂ) (m : 𝓞 E)
    (H : ℕ → Subgroup (E ≃ₐ[k] E))
    (hc : ∀ j ≤ r, Nat.card (H j) = 2^j)
    (hm : ∀ j < r, H j ≤ H (j+1))
    (γ : SL(2,ℝ)) (u : TraceData s σ m H γ)
    (y : ℕ) (hy : s.level.Coprime y) (hm' : IsCoprime (y:𝓞 E) m)
    (hdepth : (y:𝓞 E)^2 ∣ u.x - 2)
    (t : ℝ) (ht : 1 ≤ t)
    (hs : t * ((2:ℝ)^floorBits)^2 ≤ ‖σ ((y:E) * (fullLevel s.level m:E))‖^2)
    (hd : ∀ φ : E →+* ℂ, φ ≠ σ → (2:ℝ)^floorBits ≤ ‖φ ((y:E) * (fullLevel s.level m:E))‖)
    (q : Q) (hne : q ≠ 1)
    (he : q^2 - algebraMap E Q (u.x:E)*q + 1 = 0) :
    2*t < |realTrace γ| := by
  by_contra! hγ
  have hid : u.x - 2 = m^2*u.w := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 E) E _ = algebraMap (𝓞 E) E _
    rw [map_sub,map_ofNat,map_mul,map_pow]
    exact u.identityDepth
  rw [hid] at hdepth
  have hcop : IsCoprime ((y:𝓞 E)^2) (m^2) := hm'.pow
  obtain ⟨v,hv⟩ := hcop.dvd_of_dvd_mul_left hdepth
  let z : E := (v:E)/(s.level:E)^2
  have hD : (s.level:E) ≠ 0 := Nat.cast_ne_zero.mpr s.level_pos.ne'
  have hw : (v:E) = (s.level:E)^2*z := (mul_div_cancel₀ _ (pow_ne_zero 2 hD)).symm
  have hmz : z * ((y:E) * (fullLevel s.level m:E))^2 = (u.x:E) - 2 := by
    have hN : (fullLevel s.level m:E) = (s.level:E)*m := by
      change algebraMap (𝓞 E) E _ = _
      rw [fullLevel,map_mul,map_natCast]
    have hw' := congrArg (algebraMap (𝓞 E) E) hv
    rw [map_mul,map_pow,map_natCast] at hw'
    change (u.w:E) = (y:E)^2 * (v:E) at hw'
    rw [u.identityDepth,hN,hw',hw]
    ring
  have hz := all_small σ u.x z _ ht hmz hs (fun φ hφ => ⟨hd φ hφ,u.definite φ hφ⟩)
    (u.splitTrace.trans_le hγ)
  have ht0 : groupTrace (H r) z = 0 := by
    by_contra hn
    have hi := integral_orbit s H hc hm y hy v z hw (by rw [← hv]; exact u.paired)
    have hu := house_groupTrace_le (H r) z
    rw [hc r le_rfl,Nat.cast_pow,Nat.cast_ofNat] at hu
    exact orbit_small.not_ge ((one_le_house_of_isIntegral hi hn).trans
      (hu.trans (mul_le_mul_of_nonneg_left hz (by positivity))))
  have h0 := zero_on_orbit hk σ (H r) _ z _ hmz
    (fun φ hφ => ⟨lt_of_lt_of_le (by positivity) (hd φ hφ),u.definite φ hφ⟩) ht0
  rw [h0,zero_mul] at hmz
  rw [sub_eq_zero.mp hmz.symm,map_ofNat] at he
  exact hne (norm_one_rigidity q he)

end Transfer
