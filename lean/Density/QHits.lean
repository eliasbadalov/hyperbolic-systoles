import Density.QCompact
import Density.WeightedArea

open NumberField Module Matrix UpperHalfPlane MeasureTheory Finset
open scoped NumberField MatrixGroups UpperHalfPlane Classical Pointwise ENNReal
noncomputable section
namespace Density.Quat

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    {σ : Places E} {b : 𝓞 E} {R : ℝ}

abbrev Family.Index (F : Family b R) := Σ a, ↥(F.reps a)

def Family.sets (F : Family b R) (s : Signature σ (-1) b) (i : F.Index) : Set ℍ :=
  tile s R i.2.val

def Signature.unitAction (s : Signature σ (-1) b) : orderUnits (-1) b →* SL(2,ℝ) :=
  s.action.comp (identify (-1) b).symm.toMonoidHom

omit [NumberField E] in
theorem Family.label (F : Family b R) (s : Signature σ (-1) b) (z : ℍ)
    (x : Order b) (hne : x ≠ 0) (hx : small s z.toSL2R R x) :
    ∃ k : F.Index × orderUnits (-1) b,
      x = k.1.2.val * ((identify (-1) b).symm k.2).val ∧
        s.unitAction k.2 • z ∈ F.sets s k.1 := by
  let a : normList E R := ⟨nrd x,s.norm_ne hne,hx.2⟩
  obtain ⟨y,hy,u,hu⟩ := (F.covers a).2 x rfl
  have hy' : nrd y ≠ 0 := ((F.covers a).1 y hy).trans_ne a.property.1
  have htile := tile_entry s z hy' u (R := R) (by rw [← hu]; exact hx.1)
  refine ⟨(⟨a,⟨y,hy⟩⟩,identify (-1) b u), ?_, ?_⟩
  · change x = y*((identify (-1) b).symm (identify (-1) b u)).val
    rwa [MulEquiv.symm_apply_apply]
  · change s.action ((identify (-1) b).symm (identify (-1) b u)) • z ∈ tile s R y
    rwa [MulEquiv.symm_apply_apply]

theorem Family.hits [Fintype (normList E R)] (F : Family b R)
    (s : Signature σ (-1) b) {M : ℝ} (hm : 0 < M) (hr : 0 < R)
    (h : (M+1)*covol b < R^(4*finrank ℚ E)) (z : ℍ) :
    ENNReal.ofReal M ≤ ∑ i, Density.hits s.unitAction (F.sets s i) z := by
  obtain ⟨t,ht,hs⟩ := many_short s z.toSL2R (M := M+1) (by positivity) hr h
  let p := t.erase 0
  have hp : M < (p.card:ℝ) := by
    have hcard : (t.card:ℝ) ≤ (p.card:ℝ) + 1 := by
      exact_mod_cast (show t.card ≤ p.card+1 by
        unfold p
        rw [card_erase_eq_ite]
        split <;> omega)
    linarith
  choose k hk using fun x : p => F.label s z x.val (mem_erase.mp x.property).1
    (hs x.val (mem_erase.mp x.property).2)
  have hi : Function.Injective k := by
    intro x y he
    apply Subtype.ext
    rw [(hk x).1,he,← (hk y).1]
  refine le_trans ?_ (hits_lower s.unitAction (F.sets s) z k hi (fun x => (hk x).2))
  simpa using ENNReal.ofReal_le_ofReal hp.le

end Density.Quat
