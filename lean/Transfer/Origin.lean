import Transfer.Seed

open Density NumberField Module Real MeasureTheory
open scoped NumberField MatrixGroups UpperHalfPlane ENNReal
namespace Transfer

variable {E : Type} [Field E] [NumberField E] {σ : E →+* ℂ}
    {o : FullGroup σ} {g m : ℕ}

theorem Seed.depth (D : Seed o g m) (x : o.units) (t : 𝓞 E)
    (hx : D.e x ∈ Congruence.principal D.c D.b t) : t^2 ∣ o.tr x - 2 := by
  rw [D.trace]
  exact Congruence.trace_depth hx

theorem Seed.base_trace (D : Seed o g m) (x : o.units) (hx : x ≠ 1)
    (h : D.e x ∈ Congruence.principal D.c D.b 15) :
    2 * exp (2 * log 2 / 2) < |realTrace (o.split x)| := by
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_log (by norm_num)]
  have he : ((15:ℕ):𝓞 E)^2 ∣ o.tr x-2 := by simpa only [Nat.cast_ofNat] using D.depth x _ h
  apply auxiliary_trace o x hx 15 he (by norm_num)
  have hn := finrank_pos (R := ℚ) (M := E)
  push_cast
  rw [← pow_mul,mul_comm (finrank ℚ E),pow_mul]
  calc
    _ ≤ 4^finrank ℚ E * (2:ℝ)^finrank ℚ E :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) hn.ne') (by positivity)
    _ < _ := by
      rw [← mul_pow]
      exact pow_lt_pow_left₀ (by norm_num) (by norm_num) hn.ne'

theorem Seed.base_surface (D : Seed o g m) (topology : SurfaceAreaInput) (ar : AreaControl o) :
    ∃ (B : ℕ) (X : Surface (B+1)) (H : Subgroup o.units),
      0 < B ∧ log B ≤ 2035948124039 * Density.scale (finrank ℚ E) ∧ Area X ∧
      X.Γ = H.map o.split ∧ H ≤ D.J ∧
      ∀ x ∈ H, D.e x ∈ Congruence.principal D.c D.b 15 := by
  let := D.fin
  let H := (Congruence.principal D.c D.b 15).comap D.e.toMonoidHom ⊓ D.J
  obtain ⟨hfin,hidx⟩ := Congruence.reserve D.c D.b D.e D.J
  have : H.FiniteIndex := hfin
  let : Countable o.units := o.countable
  let : Countable (H.map o.split) :=
    Function.Surjective.countable (H.equivMapOfInjective o.split o.injective).surjective
  obtain ⟨K,hK,hcover⟩ := o.compact_cover
  have hc := compact_subgroup_image H o.split K hK hcover
  have ht : ∀ γ : H.map o.split, γ ≠ 1 → 2 * exp (2 * log 2 / 2) < |realTrace γ| := by
    rintro ⟨_,x,hx,rfl⟩ hne
    exact D.base_trace x (fun h => hne (Subtype.ext (by change o.split x = 1; rw [h,map_one]))) hx.1
  have hp : 0 < 2 * log 2 := mul_pos (by norm_num) (log_pos (by norm_num))
  obtain ⟨b,F,hb,⟨mark⟩,hF,hvol⟩ := topology (H.map o.split) hc
    ⟨_,hp,fun γ hγ z => displacement_of_trace γ z _ (ht γ hγ)⟩
  obtain ⟨B,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  obtain ⟨X,hX,_⟩ := surface_of_trace hb _ hc mark hp ht
  refine ⟨B,X,H,by omega,?_,⟨F,?_,hvol⟩,hX,inf_le_right,fun _ hx => hx.1⟩
  · have hle := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top H.index) ENNReal.ofReal_ne_top) (ar H F hF)
    rw [hvol,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)] at hle
    have hpos : 0 < B := by omega
    refine (log_le_log (by positivity : (0:ℝ) < B) (show (B:ℝ) ≤ (B.succ:ℝ) by exact_mod_cast Nat.le_succ B)).trans ?_
    apply common_cost (finrank_pos (R := ℚ) (M := E)) hb
      (Nat.pos_of_ne_zero D.fin.index_ne_zero) D.count D.idx D.norm
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show (H.index:ℝ) ≤ ((15:ℝ)^finrank ℚ E)^4 * D.J.index by exact_mod_cast hidx) (by positivity))
    have hg' : (2:ℝ) ≤ B.succ := by exact_mod_cast hb
    exact (le_mul_of_one_le_left (by linarith : 0 ≤ (B.succ:ℝ)-1)
      (by linarith [Real.two_le_pi] : 1 ≤ 4*π)).trans hle
  · rw [hX]
    exact hF

end Transfer
