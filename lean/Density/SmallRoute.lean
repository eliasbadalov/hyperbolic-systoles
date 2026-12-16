import Density.SmallTower
import Density.AreaMarking

open NumberField Module Finset MeasureTheory
open scoped NumberField MatrixGroups UpperHalfPlane
namespace Density

/- Keep the actual number of odd ramified primes from base_supply.
This leaves room for the extra dyadic splitting requirement. -/
set_option exponentiation.threshold 500000 in
theorem field_supply_count :
    ∃ (a : ℕ) (s : Primes.Lists a) (k : Type) (_ : Field k) (_ : NumberField k)
      (T : Finset ℕ), 22000 ≤ T.card ∧ SuitableBase a s k T := by
  obtain ⟨a,T,ha,hsq,hu,hct,hT,⟨s⟩⟩ := Primes.base_supply
  have hns : ¬IsSquare a := by
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨hpr,-,-,hd⟩ := hT q hq
    rintro ⟨z,rfl⟩
    have hdz : q ∣ z := (hpr.dvd_mul.mp hd).elim id id
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq q hpr) (mul_dvd_mul hdz hdz)
  obtain ⟨K, hfield, hnum, hreal, hk, x, hx, ht⟩ := quadratic_base hns
  obtain ⟨i, hi⟩ := quadratic_index hk x hx ht
  refine ⟨a,s,K,hfield,hnum,T,hct,?_⟩
  have hm := s.marked
  have hcount := s.count
  unfold SuitableBase
  generalize s.all = S at hm hcount ⊢
  refine ⟨hreal,hk,?_,?_,?_,?_,?_⟩
  · have hd : (discr K).natAbs ∣ 4*a := by rw [hi]; exact dvd_mul_left _ _
    calc
      _ ≤ 4*a := Nat.le_of_dvd (by positivity) hd
      _ ≤ 2^2 * 2^487082 := Nat.mul_le_mul_left _ hu
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold C; decide)
  · apply disjoint_left.mpr
    intro q hq hq'
    have hl := (hm q hq).2.1
    have hu' := (hT q hq').2.2.1
    omega
  · intro p hp
    obtain ⟨hpr,hl,hns'⟩ := hm p hp
    exact ⟨hpr, by omega, inert_of_nonsquare hk x hx hpr hns'⟩
  · intro q hq
    obtain ⟨hp,ho,-,hd⟩ := hT q hq
    exact ⟨hp, by omega, odd_discr_divisor hi hsq hp (by omega) hd⟩
  · rw [hcount]
    exact tower_threshold.trans_le (by exact_mod_cast hct)

set_option exponentiation.threshold 500000 in
theorem split_stages_of_norms (hn : Tower.QuadraticNorms) (hb : Tower.SquareCount) : SplitStages := by
  obtain ⟨a,s,k,kf,kn,T,hct,hbase⟩ := field_supply_count
  refine ⟨a,s,k,kf,kn,T,hbase,?_⟩
  obtain ⟨hreal,hk,hδ,hdis,hp,hq,_⟩ := hbase
  intro m
  obtain ⟨e,he,E,ef,en,ea,ht,hg,hd,hu,hs,_⟩ :=
    Tower.small_tower hn hb k hk hδ s.all T hdis hp hq s.count hct (max m r)
  have hdeg : finrank ℚ E = 2*finrank k E := by
    rw [← finrank_mul_finrank ℚ k E, hk]
  have hbig : m < finrank ℚ E := by
    have h : e < 2^e := Nat.lt_two_pow_self
    rw [hdeg, hd]
    omega
  have hdvd : 2^r ∣ Nat.card (E ≃ₐ[k] E) := by
    rw [IsGalois.card_aut_eq_finrank, hd]
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨H,h0,hcard,hle⟩ := binary_chain r hdvd
  refine ⟨E,ef,en,ea,ht,hg,hbig,⟨finrank k E, by omega⟩,hu,?_,hs,H,h0,hcard,hle,?_⟩
  · rw [discr_unramified k E hu, hdeg, ← mul_assoc, pow_mul]
    exact Nat.pow_le_pow_left hδ _
  · intro j hj
    exact (IntermediateField.finrank_fixedField_eq_card (H j)).trans (hcard j hj)

set_option maxRecDepth 4096 in
theorem density_of_small_tower (norms : Tower.QuadraticNorms) (count : Tower.SquareCount) : DensityTheorem := by
  obtain ⟨a,s,k,kf,kn,T,hk,stages⟩ := split_stages_of_norms norms count
  apply density_of_measured
  intro t
  obtain ⟨E,ef,en,ea,ht,hg,hn,he,_,hδ,hs,H,_,hc,hm,_⟩ := stages t
  obtain ⟨v,hv⟩ := layout_for_stage s H hk hs hc hm
  obtain ⟨m₀,h₀⟩ := v.choose_class
  have hdeg : 2 ≤ finrank ℚ E := by obtain ⟨_,_⟩ := he; omega
  obtain ⟨σ⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (E →+* ℂ) by rw [Embeddings.card]; omega)
  obtain ⟨b,sig,hb⟩ := Quat.parameter σ hdeg
  obtain ⟨K,hK,ho,harea⟩ := order_control E he hδ σ b sig hb
  have hne : b ≠ 0 := fun h => sig.split.ne' (by rw [h,map_zero])
  obtain ⟨m,hd,hmb,hl⟩ := valid_avoiding s hδ b hne (hb.trans (extra_budget hδ)) m₀
    (Layout.class_coprime (h₀ m₀ (by rw [sub_self]; exact dvd_zero _))) σ
  have h := h₀ m hd
  obtain ⟨u,w,hw⟩ := h.binary_norm hl.nonzero hmb
  have red := sig.reduction K hK ho (levelIdeal s.level m) hw
  exact ⟨_,hn,measured_of_squares surface_area (sig.group K hK ho) harea red hk.2.1 hv h hl hc hm⟩

end Density
