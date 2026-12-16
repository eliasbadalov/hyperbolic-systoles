import EveryGenus37.GridGap
import EveryGenus37.TraceCounts
import EveryGenus37.BoundsFactors
import EveryGenus37.Reduction

open Density Density.Quat NumberField Module Finset Filter
open scoped NumberField Classical
namespace EveryGenus37
open Bounds Trace

theorem arithmetic : ∀ᶠ n : ℕ in atTop, ArithmeticStep n := by
  filter_upwards [choose_multiplier,eventually_ge_atTop (162 * Fintype.card Slots)] with n hs hslots
  intro g _ t ht l u k K _ _ _ _ _ _ _ F _ hk hn hf hr hδ p e q inj hp hq hl hu hne
    marks he hν σ₀ b s hb0 hb
  subst t
  let a := finrank k F
  have ha : 0 < a := finrank_pos
  have hc : n = 2 * (a * Fintype.card Slots) := by
    unfold Slots a
    rw [Fintype.card_fin,← hr,finrank_mul_finrank,← hk,finrank_mul_finrank,hn]
  obtain ⟨G⟩ := grid_exists F hk hr e inj (fun i => (hp i).1) hq marks
  obtain ⟨M,h⟩ := hs K F g a p e q G σ₀ hn hr hc ha hδ l u hν hp he hq hu hne
  have hdet (i) : M ∉ G.family (.inl i) := by
    have hm := (G.above i).1
    intro hmem
    have hsub : conditioning G.d ≤ G.d i :=
      Ideal.dvd_iff_le.mp (dvd_mul_of_dvd_right (dvd_prod_of_mem G.d (mem_univ i)) _)
    have hone := (G.d i).sub_mem hmem (hsub h.2.1)
    rw [sub_sub_cancel] at hone
    exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr hone)
  obtain ⟨W,hW,A,v,hA,hfam,hmax,ho,hpos,-,-,hprod⟩ :=
    complete_factors G.family (G.family_injective hne) G.family_max (G.family_odd hp hq hl)
      h.1 (conditioned_odd h.2.1) hdet
  refine profiles_of_counts s p e A v hn (by rwa [Fintype.card_prod,Fintype.card_fin])
    hslots ?_ (schedule l u).2.2.1 hδ hb0 (by rwa [hn]) hA ho (fun i => (hp i).1)
    (fun i => (hp i).2.2) he ?_ ?_ h.1 hprod h.2.2.1
    (gap_for_keep G s h (fun i => (hp i).1) he hq (by omega) hne hf A v hA ho hfam hpos hprod)
  · intro i
    rw [hfam]
    change (G.d i).absNorm ≤ 2^54
    rw [(G.above i).2.2]
    exact le_trans (Nat.pow_le_pow_left hu.le 2) (by decide)
  · intro l j i
    rw [hfam]
    exact (G.top (l,j) i).2.2
  · intro l
    simp only [hfam,PrimeGrid.family,Sum.elim_inr]
    exact G.top_product (fun i => (hp i).1) (hc.symm.trans hn.symm) l

/-- Only the geometric sewing implication remains. In particular no
tower, sampling, congruence-image, or area hypothesis remains here. -/
theorem target_of_sewing (sew : SlitSewing) : Target :=
  target_of_arithmetic_and_sewing arithmetic sew

end EveryGenus37
