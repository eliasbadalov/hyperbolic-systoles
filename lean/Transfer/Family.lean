import Transfer.Tilt

open Finset Density Real NumberField Module
open scoped Classical NumberField
noncomputable section
namespace Transfer

variable {E : Type} [Field E] [NumberField E]

/-- Adapt Density.choose_avoiding to reserve the factors 3 and 5
and to permit arbitrary common rescaling of all the compact places. -/
theorem choose_tilted {Y : ℝ} (hY : 0 < Y) [IsTotallyReal E] {a : ℕ} (s : Primes.Lists a)
    (hδ : (discr E).natAbs ≤ 2^(C*finrank ℚ E)) (b : 𝓞 E) (hne : b ≠ 0)
    (hb : ((Ideal.span {b}).absNorm:ℝ) ≤ (2:ℝ)^(300000 * finrank ℚ E))
    (m₀ : 𝓞 E) (h₀ : IsCoprime m₀ (2 * (s.level:𝓞 E)^2)) (σ : E →+* ℂ) :
    ∃ m : 𝓞 E, 2 * (s.level:𝓞 E)^2 ∣ m-m₀ ∧ IsCoprime m (b*15) ∧
      ∀ φ : E →+* ℂ, tilt σ (finrank ℚ E) Y φ < (φ (fullLevel s.level m)).re ∧
        (φ (fullLevel s.level m)).re < 2*tilt σ (finrank ℚ E) Y φ := by
  have hne' : b * 15 ≠ 0 := mul_ne_zero hne (by norm_num)
  obtain ⟨m₁,hcon,hm⟩ := Quat.avoid hne' h₀
  let I := Ideal.span {((2*s.level^3:ℕ):𝓞 E) * (b * 15)}
  let w := tilt σ (finrank ℚ E) Y
  let N₁ : 𝓞 E := s.level * m₁
  have hl := s.level_pos
  have hi : I ≠ ⊥ := by
    unfold I
    rw [ne_eq,Ideal.span_singleton_eq_bot]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by positivity)) hne'
  have hvol : 2 * (4:ℝ)^finrank ℚ E * (discr E).natAbs * I.absNorm < ∏ φ, w φ / 2 := by
    have he : (I.absNorm : ℝ) =
        ((Ideal.span {((2*s.level^3:ℕ):𝓞 E) * b}).absNorm : ℝ) * (15:ℝ)^finrank ℚ E := by
      unfold I
      rw [← mul_assoc,← Ideal.span_singleton_mul_span_singleton,map_mul,
        show (15 : 𝓞 E) = ((15:ℕ):𝓞 E) by norm_num,Ideal.absNorm_span_natCast,
        RingOfIntegers.rank]
      push_cast
      rfl
    rw [he,← mul_assoc]
    apply tilt_budget σ (Embeddings.card E ℂ) hY
    refine (mul_le_mul_of_nonneg_left (saved_norm s b hb) (by positivity)).trans_lt ?_
    have hD : (0:ℝ) < (discr E).natAbs := by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero E)
    rw [volume_tight σ (Embeddings.card E ℂ)]
    exact box_budget (finrank_pos (R := ℚ) (M := E)) σ (Embeddings.card E ℂ) hD
      (by positivity) (by exact_mod_cast hδ) s.level_saving
  obtain ⟨y, hy, hbox⟩ := ideal_box E I hi (fun φ => 3*w φ/2 - (φ N₁).re)
    (fun φ => w φ/2) (fun φ => half_pos (tilt_pos σ _ hY φ)) hvol
  obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp hy
  push_cast at hx
  let z := 2 * (s.level:𝓞 E)^2
  refine ⟨m₁+z*(b*15*x),?_,?_,?_⟩
  · rw [← sub_add_sub_cancel _ m₁ m₀, add_sub_cancel_left]
    exact dvd_add (dvd_mul_right _ _) hcon
  · obtain ⟨u,v,he⟩ := hm
    refine ⟨u,v-u*z*x,?_⟩
    linear_combination he
  · have heq : fullLevel s.level (m₁+z*(b*15*x)) = N₁+y := by
      rw [hx]
      unfold fullLevel z N₁
      ring
    intro φ
    rw [heq]
    have h := abs_lt.mp (hbox φ)
    change w φ < (φ ((N₁:E) + y)).re ∧ (φ ((N₁:E) + y)).re < 2*w φ
    rw [map_add, Complex.add_re]
    constructor <;> linarith

/-- The product bound is independent of the rescaling Y. -/
theorem level_family [IsTotallyReal E] {a : ℕ} (s : Primes.Lists a)
    (hδ : (discr E).natAbs ≤ 2^(C*finrank ℚ E)) (b : 𝓞 E) (hne : b ≠ 0)
    (hb : ((Ideal.span {b}).absNorm:ℝ) ≤ (2:ℝ)^(300000 * finrank ℚ E))
    (m₀ : 𝓞 E) (h₀ : IsCoprime m₀ (2 * (s.level:𝓞 E)^2)) (σ : E →+* ℂ)
    (Y : ℝ) (hY : 0 < Y) :
    ∃ m : 𝓞 E, 2 * (s.level:𝓞 E)^2 ∣ m-m₀ ∧ IsCoprime m (b*15) ∧
      fullLevel s.level m ≠ 0 ∧
      (450000000000 * scale (finrank ℚ E) ≤ log (Ideal.span {m}).absNorm) ∧
      log (levelIdeal s.level m).absNorm ≤ ((A:ℝ)+5)*scale (finrank ℚ E) ∧
      ∀ y : ℕ, Y ≤ (y:ℝ) →
        orbitCutoff (finrank ℚ E) * (Y^finrank ℚ E)^2 * ((2:ℝ)^floorBits)^2 ≤
          ‖σ ((y:E) * (fullLevel s.level m:E))‖^2 ∧
        ∀ φ : E →+* ℂ, φ ≠ σ → (2:ℝ)^floorBits ≤ ‖φ ((y:E) * (fullLevel s.level m:E))‖ := by
  obtain ⟨m,hm,hc,hx⟩ := choose_tilted hY s hδ b hne hb m₀ h₀ σ
  let N := fullLevel s.level m
  have hu (φ : E →+* ℂ) :
      tilt σ (finrank ℚ E) Y φ < ‖φ N‖ ∧ ‖φ N‖ < 2*tilt σ (finrank ℚ E) Y φ := by
    have ht : ((φ N).re:ℂ) = φ N :=
      (IsTotallyReal.complexEmbedding_isReal φ).coe_embedding_apply N
    have hp : 0 < (φ N).re := (tilt_pos σ _ hY φ).trans (hx φ).1
    exact (show ‖φ N‖ = (φ N).re from (congrArg norm ht.symm).trans
      (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp])).symm ▸ hx φ
  have ht := tilt_norm σ (Embeddings.card E ℂ) hY (fun φ => ‖φ N‖) hu
  refine ⟨m,hm,hc,?_,?_,?_,?_⟩
  · have h := (tilt_pos σ _ hY σ).trans (hu σ).1
    intro hzero
    change N = 0 at hzero
    rw [hzero, show ((0:𝓞 E):E) = 0 by rfl,map_zero,norm_zero] at h
    exact lt_irrefl _ h
  · have hd := s.level_pos
    have hm' : m ≠ 0 := by
      intro h
      have hpos := (tilt_pos σ _ hY σ).trans (hu σ).1
      have he : N = 0 := by unfold N fullLevel; rw [h,mul_zero]
      rw [he, show ((0:𝓞 E):E) = 0 by rfl,map_zero,norm_zero] at hpos
      exact lt_irrefl _ hpos
    have hx : 0 < (Ideal.span {m}).absNorm :=
      Nat.pos_of_ne_zero (by rwa [ne_eq,Ideal.absNorm_eq_zero_iff,Ideal.span_singleton_eq_bot])
    have hn := ht.1
    rw [← absNorm_embedding_product] at hn
    have hN : N = (s.level:𝓞 E) * m := rfl
    rw [hN,← Ideal.span_singleton_mul_span_singleton,map_mul,Ideal.absNorm_span_natCast,
      RingOfIntegers.rank,Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),
      log_pow,A_eq] at hn
    have hu' := log_le_log (by exact_mod_cast hd : (0:ℝ) < s.level)
      (show (s.level:ℝ) ≤ 2^d by exact_mod_cast s.level_bound)
    rw [log_pow,d_eq] at hu'
    have hm'' := mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
    have hs := scale_pos (finrank_pos (R := ℚ) (M := E))
    unfold scale at *
    push_cast at hn hm''
    linarith only [hn,hm'',hs]
  · unfold levelIdeal
    rw [absNorm_embedding_product]
    exact (tilt_norm σ (Embeddings.card E ℂ) hY (fun φ => ‖φ N‖) hu).2
  · intro y hy
    simpa only [map_mul,map_natCast,norm_mul,Complex.norm_natCast] using
      tilt_gain σ (finrank ℚ E) hY hy (fun φ => ‖φ N‖) (fun φ => (hu φ).1)

end Transfer
