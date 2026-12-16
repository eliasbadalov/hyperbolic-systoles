import Density
import Transfer.Harvest
import Transfer.Fold
import Transfer.Substage

open Density NumberField Module Filter
open scoped NumberField
namespace Transfer

set_option maxRecDepth 4096
set_option exponentiation.threshold 500000

theorem choose_field (k : Type) [Field k] [NumberField k] (S : Finset ℕ)
    {j e : ℕ} (he : j ≤ e) (hs : Tower.Small k S e) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra k M),
      IsTotallyReal M ∧ IsGalois k M ∧ finrank k M = 2^j ∧
      differentIdeal (𝓞 k) (𝓞 M) = ⊤ ∧ (∀ p ∈ S, MarkedSplit k M p) := by
  obtain ⟨L,lf,ln,la,lt,lg,hd,hu,hsp,_⟩ := hs
  obtain ⟨M,hr,hg,hm⟩ := exact_substage he hd
  exact ⟨M,inferInstance,inferInstance,inferInstance,hr,hg,hm,Tower.different_below M hu,
    fun p hp => split_below M (p := p) (hsp p hp)⟩

/-- Density.SmallRoute with a normal fixed field at the prescribed
index, followed by the variable common level and the reserved primes. -/
theorem uniform_native {g j m : ℕ} (hj : r ≤ j) (w : Window g (2^(j+1)) m) :
    ∃ B, Nonempty (Native g (2^(j+1)) m B) := by
  obtain ⟨a,s,k,kf,kn,T,hct,hbase⟩ := field_supply_count
  have hb0 := hbase
  obtain ⟨hreal,hk,hδ,hdis,hp,hq,_⟩ := hb0
  obtain ⟨e,he,hsmall⟩ :=
    Tower.small_tower Tower.quadratic_norms Tower.square_count k hk hδ
      s.all T hdis hp hq s.count hct j
  obtain ⟨M,mf,mn,ma,hr,hg,hm,hdiff,hs'⟩ := choose_field k s.all he hsmall
  have hdeg : finrank ℚ M = 2 * finrank k M := by
    rw [← finrank_mul_finrank ℚ k M,hk]
  have hsize : finrank ℚ M = 2^(j+1) := by rw [hdeg,hm,pow_succ']
  have hbound : (discr M).natAbs ≤ 2^(C*finrank ℚ M) := by
    rw [discr_unramified k M hdiff,hdeg,← mul_assoc,pow_mul]
    exact Nat.pow_le_pow_left hδ _
  have hdvd : 2^r ∣ Nat.card (M ≃ₐ[k] M) := by
    rw [IsGalois.card_aut_eq_finrank,hm]
    exact pow_dvd_pow 2 hj
  obtain ⟨H,_,hc,hmono⟩ := binary_chain r hdvd
  obtain ⟨v,hv⟩ := layout_for_stage s H hbase hs' hc hmono
  have heven : Even (finrank ℚ M) := ⟨finrank k M,by omega⟩
  have hbig : 2 ≤ finrank ℚ M := by have := finrank_pos (R := k) (M := M); omega
  obtain ⟨σ⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (M →+* ℂ) by rw [Embeddings.card]; omega)
  obtain ⟨b,sig,hb⟩ := Quat.parameter σ hbig
  obtain ⟨K,hK,ho,harea⟩ := order_control M heven hbound σ b sig hb
  have hne : b ≠ 0 := fun h => sig.split.ne' (by rw [h,map_zero])
  rw [← hsize] at w ⊢
  obtain ⟨D⟩ := make_seed w hbound sig hne (hb.trans (extra_budget hbound)) K hK ho
    hk hv hc hmono
  exact D.native w surface_area harea

theorem uniform_blocks :
    ∀ᶠ g : ℕ in atTop, ∃ n m B, Window g n m ∧ Nonempty (Blocks g n m B) := by
  filter_upwards [windows r] with g h
  obtain ⟨j,m,hj,w⟩ := h
  obtain ⟨B,⟨D⟩⟩ := uniform_native hj w
  obtain ⟨C,hC⟩ := native_blocks surface_area w D
  exact ⟨_,_,C,w,hC⟩

theorem above_four_thirds (area : MarkedArea) (join : PreparedChain)
    (sew : ∀ᶠ g in atTop, DoubleConstruction g) : AllGenusGain (1/400000) :=
  all_of_blocks (chain_of_prepared area join) sew uniform_blocks

theorem gain_of_fold (area : MarkedArea) (join : PreparedChain)
    (fold : ∀ᶠ g in atTop, FoldBound g) : AllGenusGain (1/400000) := by
  apply above_four_thirds area join
  filter_upwards [two_budget,fold] with g b h
  exact double_of_fold surface_area area b h

end Transfer
