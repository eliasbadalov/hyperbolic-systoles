import Transfer.Origin

open Density NumberField Module Real
open scoped NumberField MatrixGroups UpperHalfPlane
namespace Transfer

variable {E : Type} [Field E] [NumberField E] {σ : E →+* ℂ}
    {o : FullGroup σ} {g m : ℕ}

theorem Seed.low_trace (D : Seed o g m) (w : Window g (finrank ℚ E) m)
    (x : o.units) (hj : x ∈ D.J) (hx : x ≠ 1) (i : Fin 460000000000)
    (h : D.e x ∈ Congruence.principal D.c D.b (extra (m-i.val) 0 : 𝓞 E)) :
    2 * exp (lowerLength g/2) < |realTrace (o.split x)| := by
  have hpos : 0 < log g := log_pos (by exact_mod_cast (show 1 < g from w.genus))
  have he : 0 < lowerLength g := by unfold lowerLength; positivity
  let y := extra (m-i.val) 0
  have hd := (D.coprime (m-i.val) 0).pow.mul_dvd
    (D.depth x _ h) (D.principal x hj)
  rw [← mul_pow] at hd
  apply element_trace o x hx _ hd (one_le_exp_iff.mpr (by positivity))
  rw [← Ideal.span_singleton_mul_span_singleton,map_mul,Ideal.absNorm_span_natCast,
    RingOfIntegers.rank,Nat.cast_mul,Nat.cast_pow]
  apply w.lower_cutoff i.val i.isLt.le y _ _ _ D.normLower
  · simpa [y] using extra_lb (m-i.val) 0
  · exact Nat.pos_of_ne_zero
      (by rw [ne_eq,Ideal.absNorm_eq_zero_iff,Ideal.span_singleton_eq_bot]; exact D.nonzero)

theorem Seed.native (D : Seed o g m) (w : Window g (finrank ℚ E) m)
    (topology : SurfaceAreaInput) (ar : AreaControl o) :
    ∃ B, Nonempty (Native g (finrank ℚ E) m B) := by
  obtain ⟨B,X,H,hb,hu,ha,hX,hJ,hf⟩ := D.base_surface topology ar
  suffices ∃ f : X.Γ →* Quat.Ones D.c D.b,
      (∀ x, f x ∈ Congruence.principal D.c D.b 15) ∧
      (∀ i j, 3^m ≤ 3^i * 5^j → Gap (Congruence.level f i j) (upperLength g)) ∧
      (∀ i : Fin 460000000000, Gap (Congruence.level f (m-i.val) 0) (lowerLength g)) by
    obtain ⟨f,hf',hl,ht⟩ := this
    refine ⟨B,⟨⟨hb,hu,X,ha,Congruence.level f,Congruence.level_index f hf',hl,ht,?_⟩⟩⟩
    intro i K hK
    have hmi : i.val ≤ m := by have := w.level_size.1; omega
    exact Congruence.level_refine f hmi K hK
  rw [hX]
  let e := H.equivMapOfInjective o.split o.injective
  let f := D.e.toMonoidHom.comp (H.subtype.comp e.symm.toMonoidHom)
  have hne (x : H) (hx : e x ≠ 1) : x.val ≠ 1 :=
    fun h => hx ((congrArg e (Subtype.ext h : x = 1)).trans (map_one e))
  have he (x : H) : f (e x) = D.e x.val := by
    change D.e (e.symm (e x)).val = _
    rw [MulEquiv.symm_apply_apply]
  refine ⟨f,fun x => hf _ (e.symm x).property,?_,?_⟩
  · intro i j hij γ hγ hγ' z
    obtain ⟨x,rfl⟩ := e.surjective γ
    change f (e x) ∈ Congruence.principal D.c D.b (extra i j : 𝓞 E) at hγ
    rw [he] at hγ
    exact (displacement_of_trace (o.split x.val) z _ (D.high _ (hJ x.property)
      (hne x hγ') _ _ hij hγ)).le
  · intro i γ hγ hγ' z
    obtain ⟨x,rfl⟩ := e.surjective γ
    change f (e x) ∈ Congruence.principal D.c D.b (extra (m-i.val) 0 : 𝓞 E) at hγ
    rw [he] at hγ
    exact (displacement_of_trace (o.split x.val) z _ (D.low_trace w _ (hJ x.property) (hne x hγ') i hγ)).le

end Transfer
