import Density.OddNorm
import Density.Unsigned

open NumberField
open scoped NumberField
namespace Density

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]
    {D p : ℕ} {m b : 𝓞 E}

theorem SplitOrbit.global_root (o : SplitOrbit k E p) (hp : p.Prime) (ho : 2 < p) :
    ∃ x : 𝓞 E, (p:𝓞 E)^2 ∣ x^2+1 := by
  obtain ⟨u,hu⟩ := o.root hp ho
  obtain ⟨x,hx⟩ := o.components_onto fun _ => u
  exact ⟨x,o.reduction.faithful _ (fun g => by
    change component o.reduction g (x^2+1) = 0
    rw [map_add,map_pow,map_one,hx,hu,neg_add_cancel])⟩

theorem Layout.marked_square (v : Layout k E D)
    (P : Ideal (𝓞 E)) [P.IsPrime] (h : (D:𝓞 E) ∈ P) :
    IsSquare (-1 : 𝓞 E ⧸ P) := by
  rw [v.product,Nat.cast_prod] at h
  obtain ⟨p,hp,ht⟩ := Ideal.IsPrime.prod_mem_iff.mp h
  let i : v.S := ⟨p,hp⟩
  obtain ⟨x,hx⟩ := (v.plan i).orbit.global_root (v.prime i) (v.odd i)
  have he : x^2+1 ∈ P :=
    (Ideal.span_singleton_le_iff_mem P).mpr ht
      (Ideal.mem_span_singleton.mpr ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hx))
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_add,map_pow,map_one,add_eq_zero_iff_eq_neg] at he
  exact ⟨Ideal.Quotient.mk P x, he.symm.trans (pow_two _)⟩

theorem Layout.Fits.binary_norm {v : Layout k E D} (h : v.Fits m)
    (hn : fullLevel D m ≠ 0) (hb : IsCoprime m b) :
    let f := Ideal.Quotient.mk ((levelIdeal D m)^2)
    ∃ u w, u^2 - f (-1)*w^2 = f b := by
  obtain ⟨u,w,hu⟩ := Quat.norm_mod_square (b := b) hn h.odd_level (fun P hP => by
    have : P.val.IsMaximal := P.property.1
    exact v.marked_square _ ((Ideal.IsPrime.mem_or_mem (inferInstance : P.val.IsPrime)
      P.property.2).resolve_right (Ideal.IsPrime.notMem_of_isCoprime_of_mem hb.symm hP)))
  exact ⟨u,w,by rw [map_neg,map_one,neg_one_mul,sub_neg_eq_add]; exact hu⟩

end Density
