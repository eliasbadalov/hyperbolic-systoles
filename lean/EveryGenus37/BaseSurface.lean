import EveryGenus37.OrderArea
import Density.AreaMarking
import Transfer.Origin
import Transfer.ExactCover

/-! The small auxiliary subgroup lies inside the explicit integral order.
The real area of its marked quotient is bounded independently of all
subsequent signed congruences. Compare Transfer.Origin.Seed.base_surface. -/

open Density NumberField Module Real MeasureTheory
open Transfer Transfer.Congruence
open scoped NumberField MatrixGroups UpperHalfPlane ENNReal
namespace EveryGenus37
variable {E : Type} [Field E] [NumberField E] {σ : E →+* ℂ}
    {r : ℕ}

theorem positive_three (o : FullGroup σ) (x : o.units) (hx : x ≠ 1)
    (hd : (3 : 𝓞 E)^2 ∣ o.tr x - 2) :
    2 * exp (2 * log 2 / 2) < |realTrace (o.split x)| := by
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_log (by norm_num)]
  apply auxiliary_trace o x hx 3 (by simpa only [Nat.cast_ofNat] using hd) (by norm_num)
  have hn := finrank_pos (R := ℚ) (M := E)
  push_cast
  rw [← pow_mul,mul_comm (finrank ℚ E),pow_mul]
  calc
    _ ≤ 4^finrank ℚ E * (2:ℝ)^finrank ℚ E :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) hn.ne') (by positivity)
    _ < _ := by
      rw [← mul_pow]
      exact pow_lt_pow_left₀ (by norm_num) (by norm_num) hn.ne'

theorem marked_base (o : FullGroup σ) (ar : OrderArea r o)
    (H : Subgroup o.units) [H.FiniteIndex] (hi : H.index ≤ (3^finrank ℚ E)^4)
    (h : ∀ x ∈ H, (3 : 𝓞 E)^2 ∣ o.tr x - 2) :
    ∃ (B : ℕ) (X : Surface (B+1)),
      0 < B ∧ B ≤ 2^((orderBits r + 20)*finrank ℚ E) ∧ Area X ∧ X.Γ = H.map o.split := by
  let : Countable o.units := o.countable
  let : Countable (H.map o.split) :=
    Function.Surjective.countable (H.equivMapOfInjective o.split o.injective).surjective
  obtain ⟨K,hK,hcover⟩ := o.compact_cover
  have hc := compact_subgroup_image H o.split K hK hcover
  have ht : ∀ γ : H.map o.split, γ ≠ 1 → 2 * exp (2 * log 2 / 2) < |realTrace γ| := by
    rintro ⟨_,x,hx,rfl⟩ hne
    exact positive_three o x (fun e => hne (Subtype.ext (by change o.split x = 1; rw [e,map_one])))
      (h x hx)
  have hpos : 0 < 2 * log 2 := mul_pos (by norm_num) (log_pos (by norm_num))
  obtain ⟨b,F,hb,⟨mark⟩,hF,hvol⟩ := surface_area (H.map o.split) hc
    ⟨_,hpos,fun γ hγ z => displacement_of_trace γ z _ (ht γ hγ)⟩
  obtain ⟨B,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  obtain ⟨X,hX,_⟩ := surface_of_trace hb _ hc mark hpos ht
  refine ⟨B,X,by omega,?_,⟨F,?_,hvol⟩,hX⟩
  · have hle := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top H.index) ENNReal.ofReal_ne_top) (ar H F hF)
    rw [hvol,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity),
      Nat.cast_succ,add_sub_cancel_right] at hle
    have hB := (le_mul_of_one_le_left (Nat.cast_nonneg B : (0:ℝ) ≤ B)
      (by linarith [Real.two_le_pi] : 1 ≤ 4*π)).trans hle
    have h' : B ≤ H.index * 2^((orderBits r + 12)*finrank ℚ E) := by exact_mod_cast hB
    apply h'.trans
    have h3 := hi.trans (Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (finrank ℚ E)) 4)
    apply (Nat.mul_le_mul_right _ h3).trans
    rw [← pow_mul,← pow_mul,← pow_add]
    exact le_of_eq (by congr 1; ring)
  · rw [hX]
    exact hF

theorem order_base (o : FullGroup σ) (ar : OrderArea r o)
    {b : 𝓞 E} (e : o.units ≃* Quat.Ones (-1) b)
    (he : ∀ x, o.tr x = 2 * (e x).val.re) :
    let H := (principal (-1) b 3).comap e.toMonoidHom
    ∃ (B : ℕ) (X : Surface (B+1)),
      0 < B ∧ B ≤ 2^((orderBits r + 20)*finrank ℚ E) ∧ Area X ∧ X.Γ = H.map o.split := by
  obtain ⟨hfin,hidx⟩ := principal_index (-1) b 3 (by norm_num)
  have hcard : Nat.card (Residue (3:𝓞 E)) = 3^finrank ℚ E := by simpa using card_residue E 3
  rw [hcard] at hidx
  refine marked_base o ar _ ((Subgroup.index_comap_of_surjective
    (H := principal (-1) b 3) (f := e.toMonoidHom) e.surjective).trans_le hidx) ?_
  intro x hx
  rw [he]
  exact trace_depth (x := e x) hx

end EveryGenus37
