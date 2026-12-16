import EveryGenus37.Realize

open Density Density.Quat NumberField Module Filter
open scoped NumberField
namespace EveryGenus37
open Bounds

/-- Outstanding arithmetic interface at a given absolute degree. Only the
second reserve is needed for the integral order. The denominator depth,
all prime bounds, and both splitting conditions are explicit. -/
def ArithmeticStep (n : ℕ) : Prop :=
  ∀ (g : ℕ), 2 ≤ g →
    ∀ (t : ℝ), t = level n g → 28300000 ≤ t → t ≤ 56600000 →
    ∀ (k K : Type) [Field k] [NumberField k] [IsTotallyReal k]
      [Field K] [NumberField K] [IsTotallyReal K] [Algebra k K] (F : IntermediateField k K)
      [IsTotallyReal F],
      finrank ℚ k = 2 → finrank ℚ K = n → 40 ≤ finrank ℚ F → finrank F K = 2^240 →
      (discr K).natAbs ≤ 2^(seedBits t*n) →
      ∀ (p e : Fin (count t) → ℕ) (q : ℕ),
        Function.Injective p → (∀ i, (p i).Prime ∧ 2^16 < p i ∧ p i < 2^27) →
        q.Prime → 2^16 < q → q < 2^27 → (∀ i, p i ≠ q) →
        (∀ a, (a = q ∨ ∃ i, a = p i) → (primeIdealOf k a).IsPrime ∧
          MarkedSplit k K a ∧ MarkedSplit k F a) →
        (∀ i, 1 ≤ e i ∧ e i ≤ 2) → (seedBits t : ℝ) + 20 ≤ t+200-nu p e →
        ∀ (σ₀ : K →+* ℂ) (b : 𝓞 K) (s : Signature σ₀ (-1) b),
          b ≠ 0 → ((Ideal.span {b}).absNorm:ℝ) ≤ 2^n * Real.sqrt (discr K).natAbs →
          Profiles s g n p e

theorem reduction_at {g n j : ℕ} (step : ArithmeticStep n) (sew : SlitSewing)
    (place : PlacementAt g) (hg : 2 ≤ g) (hj : 5 ≤ j) (hn : n = 2^(j+241))
    (l : 28300000 ≤ level n g) (u : level n g ≤ 56600000) :
    ∃ Y : Surface g, lengthGoal g ≤ sys Y := by
  let t := level n g
  have cap := (count_bounds l u).2.1
  obtain ⟨k,kf,kn,P,hm,kr,hk,-,hi,stages⟩ := active_stages l u
  obtain ⟨K,Kf,Kn,Ka,F,Kr,Fr,-,-,hK,hF,hr,-,hδ,hsp⟩ := stages j
  have hdeg := hK.trans hn.symm
  have hf : 40 ≤ finrank ℚ F := by
    rw [hF]
    exact le_trans (by decide : 40 ≤ 2^6) (Nat.pow_le_pow_right (by decide) (by omega))
  have he : Even (finrank ℚ K) := by rw [hK,pow_succ]; exact even_two.mul_left _
  have ha : 2 ≤ finrank ℚ K := by
    rw [hK]
    exact le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨σ₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (K →+* ℂ) by
    rw [Embeddings.card]; omega)
  obtain ⟨b,s,B,X,f,-,hact,hB,hcap,-,hb,hb'⟩ := explicit_base σ₀ he ha hδ
  obtain ⟨hp,inj,base,m,-,hlo,hhi⟩ := choose_marked_depth l u hm
  let p := fun i : Fin (count t) => markAt P i.val
  let q := markAt P (count t + 1)
  have hq : q.Prime ∧ 2^16 < q ∧ q < 2^27 := by
    unfold q t
    rw [mark_eq P _ (by omega)]
    exact hm.1 _
  have hne (i : Fin (count t)) : p i ≠ q := by
    have h : count t ≤ 2097152 := cap
    exact (active_inj P (k := count t + 2) (by omega)).ne
      (show (⟨i,by omega⟩ : Fin (count t+2)) ≠ ⟨count t+1,by omega⟩ by
        intro e
        have := congrArg Fin.val e
        simp only at this
        omega)
  have marks (a : ℕ) (h : a = q ∨ ∃ i, a = p i) :
      (primeIdealOf k a).IsPrime ∧ MarkedSplit k K a ∧ MarkedSplit k F a := by
    have h' : ∃ i < count t + 2, a = markAt P i := by
      rcases h with h|⟨i,h⟩
      · exact ⟨count t+1,by omega,h⟩
      · exact ⟨i,by omega,h⟩
    obtain ⟨i,hii,rfl⟩ := h'
    refine ⟨?_,hsp i hii⟩
    have : count t ≤ 2097152 := cap
    rw [mark_eq P i (by omega)]
    exact hi _
  rw [hdeg] at hb' hcap hδ
  have h := step g hg t rfl l u k K F hk hdeg hf hr hδ p (degrees m) q inj hp
    hq.1 hq.2.1 hq.2.2 hne marks (one_two m) hlo σ₀ b s hb hb'
  exact realize_profiles sew place hg (by omega) l u (fun i => (hp i).1) inj
    (fun i => (one_two m i).1) base hhi hB hcap X s f hact h

theorem target_of_arithmetic_and_sewing (arith : ∀ᶠ n in atTop, ArithmeticStep n)
    (sew : SlitSewing) : Target := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp arith
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((choose_dyadic (m+246)).and Slit.placement_at)
  refine ⟨N,fun g hg => ?_⟩
  obtain ⟨⟨i,hi,l,u⟩,place⟩ := hN g.toNat (by omega)
  have hpow : i < 2^i := Nat.lt_two_pow_self
  obtain ⟨Y,hY⟩ := reduction_at (j := i-241) (hm (2^i) (by omega)) sew place
    (by omega) (by omega) (by rw [Nat.sub_add_cancel (by omega)]) l u.le
  refine ⟨Y,?_⟩
  have hc : (g.toNat : ℝ) = (g : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ g)
  unfold lengthGoal alpha at hY
  rw [hc] at hY
  linarith

end EveryGenus37
