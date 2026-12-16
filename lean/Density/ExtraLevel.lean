import Density.LevelSaving
import Density.Residues
import Density.IdealBox
import Density.Level

open NumberField Module Finset
open scoped NumberField Classical
namespace Density

variable {E : Type} [Field E] [NumberField E]

theorem saved_norm {a : ℕ} (s : Primes.Lists a) (b : 𝓞 E)
    (hb : ((Ideal.span {b}).absNorm:ℝ) ≤ (2:ℝ)^(300000 * finrank ℚ E)) :
    ((Ideal.span {((2*s.level^3:ℕ):𝓞 E) * b}).absNorm:ℝ) ≤
      (2*(2^100000*(s.level:ℝ))^3)^finrank ℚ E := by
  rw [← Ideal.span_singleton_mul_span_singleton, map_mul,
    Ideal.absNorm_span_natCast,RingOfIntegers.rank]
  push_cast
  apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
  rw [pow_mul,← mul_pow]
  apply le_of_eq
  congr 1
  rw [mul_pow, ← pow_mul, show (100000:ℕ)*3 = 300000 by decide]
  rw [mul_assoc,mul_comm ((s.level:ℝ)^3)]

theorem choose_avoiding [IsTotallyReal E] {a : ℕ} (s : Primes.Lists a)
    (hδ : (discr E).natAbs ≤ 2^(C*finrank ℚ E)) (b : 𝓞 E) (hne : b ≠ 0)
    (hb : ((Ideal.span {b}).absNorm:ℝ) ≤ (2:ℝ)^(300000 * finrank ℚ E))
    (m₀ : 𝓞 E) (h₀ : IsCoprime m₀ (2 * (s.level:𝓞 E)^2)) (σ : E →+* ℂ) :
    ∃ m : 𝓞 E, 2 * (s.level:𝓞 E)^2 ∣ m-m₀ ∧ IsCoprime m b ∧
      ∀ φ : E →+* ℂ, sizeAt σ (finrank ℚ E) φ < (φ (fullLevel s.level m)).re ∧
        (φ (fullLevel s.level m)).re < 2*sizeAt σ (finrank ℚ E) φ := by
  obtain ⟨m₁,hcon,hm⟩ := Quat.avoid hne h₀
  let I := Ideal.span {((2*s.level^3:ℕ):𝓞 E) * b}
  let w := sizeAt σ (finrank ℚ E)
  let N₁ : 𝓞 E := s.level * m₁
  have hl := s.level_pos
  have hi : I ≠ ⊥ := by
    unfold I
    rw [ne_eq,Ideal.span_singleton_eq_bot]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by positivity)) hne
  have hvol : 2 * (4:ℝ)^finrank ℚ E * (discr E).natAbs * I.absNorm < ∏ φ, w φ / 2 := by
    refine (mul_le_mul_of_nonneg_left (saved_norm s b hb) (by positivity)).trans_lt ?_
    have hD : (0:ℝ) < (discr E).natAbs := by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero E)
    exact box_budget (finrank_pos (R := ℚ) (M := E)) σ (Embeddings.card E ℂ) hD
      (by positivity) (by exact_mod_cast hδ) s.level_saving
  obtain ⟨y, hy, hbox⟩ := ideal_box E I hi (fun φ => 3*w φ/2 - (φ N₁).re)
    (fun φ => w φ/2) (fun φ => half_pos (size_pos σ _ φ)) hvol
  obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp hy
  push_cast at hx
  let z := 2 * (s.level:𝓞 E)^2
  refine ⟨m₁+z*(b*x),?_,?_,?_⟩
  · rw [← sub_add_sub_cancel _ m₁ m₀, add_sub_cancel_left]
    exact dvd_add (dvd_mul_right _ _) hcon
  · obtain ⟨u,v,he⟩ := hm
    refine ⟨u,v-u*z*x,?_⟩
    linear_combination he
  · have heq : fullLevel s.level (m₁+z*(b*x)) = N₁+y := by
      rw [hx]
      unfold fullLevel z N₁
      ring
    intro φ
    rw [heq]
    have h := abs_lt.mp (hbox φ)
    change w φ < (φ ((N₁:E) + y)).re ∧ (φ ((N₁:E) + y)).re < 2*w φ
    rw [map_add, Complex.add_re]
    constructor <;> linarith

theorem valid_avoiding [IsTotallyReal E] {a : ℕ} (s : Primes.Lists a)
    (hδ : (discr E).natAbs ≤ 2^(C*finrank ℚ E)) (b : 𝓞 E) (hne : b ≠ 0)
    (hb : ((Ideal.span {b}).absNorm:ℝ) ≤ (2:ℝ)^(300000 * finrank ℚ E))
    (m₀ : 𝓞 E) (h₀ : IsCoprime m₀ (2 * (s.level:𝓞 E)^2)) (σ : E →+* ℂ) :
    ∃ m : 𝓞 E, 2 * (s.level:𝓞 E)^2 ∣ m-m₀ ∧ IsCoprime m b ∧ ValidLevel σ s.level m := by
  obtain ⟨m,hm,hc,hx⟩ := choose_avoiding s hδ b hne hb m₀ h₀ σ
  let N := fullLevel s.level m
  have hu (φ : E →+* ℂ) :
      sizeAt σ (finrank ℚ E) φ < ‖φ N‖ ∧ ‖φ N‖ < 2*sizeAt σ (finrank ℚ E) φ := by
    have ht : ((φ N).re:ℂ) = φ N :=
      (IsTotallyReal.complexEmbedding_isReal φ).coe_embedding_apply N
    have hp : 0 < (φ N).re := (size_pos σ _ φ).trans (hx φ).1
    exact (show ‖φ N‖ = (φ N).re from (congrArg norm ht.symm).trans
      (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp])).symm ▸ hx φ
  refine ⟨m,hm,hc,?_,?_,?_,?_⟩
  · have h := (size_pos σ _ σ).trans (hu σ).1
    intro hzero
    change N = 0 at hzero
    rw [hzero, show ((0:𝓞 E):E) = 0 by rfl,map_zero,norm_zero] at h
    exact lt_irrefl _ h
  · rw [← size_first σ]
    exact pow_le_pow_left₀ (size_pos σ _ σ).le (hu σ).1.le _
  · intro φ hφ
    rw [← size_other σ (finrank ℚ E) φ hφ]
    exact (hu φ).1.le
  · unfold levelIdeal
    rw [absNorm_embedding_product]
    exact log_norm_bounds σ (Embeddings.card E ℂ) (fun φ => ‖φ N‖) hu

end Density
