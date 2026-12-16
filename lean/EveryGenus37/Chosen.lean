import EveryGenus37.GridSpec
import EveryGenus37.BoundsTarget
import EveryGenus37.BoundsKeep
import EveryGenus37.PairLabels
import EveryGenus37.Depth
import EveryGenus37.Seam

open NumberField Module Density Finset Real Filter
open scoped NumberField Classical
noncomputable section
namespace EveryGenus37
open Bounds Trace

variable {K F : Type} [Field F] [Field K] [NumberField F] [NumberField K]
    [IsTotallyReal K] [Algebra F K] {a c q : ℕ} {p e : Fin c → ℕ}

def Chosen (G : PrimeGrid F K a p e q) (M : 𝓞 K) (σ₀ : K →+* ℂ) (g n : ℕ) : Prop :=
  M ≠ 0 ∧ M-1 ∈ conditioning G.d ∧
  bits n |(Algebra.norm ℚ (((∏ i, p i ^ e i : ℕ) : K) * (M : K)) : ℝ)| ≤ level n g+201 ∧
  ∀ T : Finset (Fin c), Tᶜ.card ≤ 1 →
    let C := ((∏ i ∈ T, p i ^ e i : ℕ) : 𝓞 F)
    let d := algebraMap F K (C : F) * (M : K)
    (∀ ρ : K →+* ℂ, ρ ≠ σ₀ → 4 * (finrank F K : ℝ) ≤ 3 * atReal ρ d ^ 2) ∧
    2 ≤ atReal σ₀ d ∧ lengthGoal g ≤ 4 * Real.log (atReal σ₀ d) ∧
    ∃ (label : Rows c a → Slots → Option (Fin (pairs n (level n g))))
      (τ : Rows c a → Slots → Slots),
      (∀ j, ∃ l i, label l i = some j) ∧
      (∀ l, Function.Involutive (τ l)) ∧ (∀ l i, label l (τ l i) = label l i) ∧
      ∀ l i, label l i ≠ none → l.1 ∈ T ∧ τ l i ≠ i ∧ IsUnit (G.σ l i M) ∧
        (G.σ l (τ l i) M) ^ 2 = -((G.σ l i M)^2)

set_option maxRecDepth 4096 in
theorem choose_multiplier :
    ∀ᶠ n : ℕ in atTop, ∀ (K F : Type) [Field K] [NumberField K] [IsTotallyReal K]
      [Field F] [NumberField F] [Algebra F K] (g a : ℕ)
      (p e : Fin (count (level n g)) → ℕ) (q : ℕ) (G : PrimeGrid F K a p e q)
      (σ₀ : K →+* ℂ), finrank ℚ K = n → finrank F K = 2^240 →
      n = 2 * (a * Fintype.card Slots) → 0 < a →
      (discr K).natAbs ≤ 2^(seedBits (level n g)*n) →
      28300000 ≤ level n g → level n g ≤ 56600000 →
      (seedBits (level n g) : ℝ) + 20 ≤ level n g + 200 - nu p e →
      (∀ i, (p i).Prime ∧ 2^16 < p i ∧ p i < 2^27) → (∀ i, 1 ≤ e i ∧ e i ≤ 2) →
      q.Prime → q < 2^27 → (∀ i, p i ≠ q) →
      ∃ M : 𝓞 K, Chosen G M σ₀ g n := by
  filter_upwards [target_sample (((2:ℝ)^54)^Fintype.card Slots)] with n hs
  intro K F _ _ _ _ _ _ g a p e q G σ₀ hK hr hc ha hδ l u hν hp he hq h27 hne
  let t := level n g
  have hck : 0 < count t := lt_of_lt_of_le (by decide) (count_bounds l u).1
  let : NeZero (count t) := ⟨hck.ne'⟩
  let : NeZero a := ⟨ha.ne'⟩
  let : ∀ j, Fintype (G.Ring j) := fun j => @Fintype.ofFinite _ (G.finite_ring j)
  have hpos (i) := (hp i).1.pos
  let d := ∏ i, p i ^ e i
  have hd : 0 < d := prod_pos fun i _ => pow_pos (hpos i) _
  let A := Real.sqrt (4 * (2 : ℝ)^240 / 3)
  have hA : 0 < A := by unfold A; positivity
  have hsq : A^2 = 4 * (2 : ℝ)^240 / 3 := Real.sq_sqrt (by positivity)
  obtain ⟨hj,hj'⟩ := conditioning_cost hq h27 (D := G.d) (fun i => (G.above i).2.2)
  rw [hK] at hj'
  have slots : 2 * (Fintype.card (Rows (count t) a) * Fintype.card Slots) = n * count t := by
    unfold Rows
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (show 2 * (count t*a*Fintype.card Slots) =
      2*(a*Fintype.card Slots)*count t by ring).trans (congrArg (· * count t) hc.symm)
  obtain ⟨M,m,i,f,hM,hnorm,hcoords,hi,hf,hunit,hmatch,hkeep⟩ :=
    hs K (Rows (count t) a) Slots G.Ring σ₀ (conditioning G.d) (seedBits t) d A g
      (nu p e) G.σ hK hj hj' hδ hν l hd (prod_log hpos e) hA hsq (Fintype.card_fin _)
      slots (G.ring_data hp he) G.onto (G.coprime_marks hp hq hne) G.cop
  have hM0 : M ≠ 0 := by
    intro hz
    have h := hnorm.1
    rw [hz] at h
    simp [bits] at h
    linarith
  refine ⟨M,hM0,hM,hnorm.2,?_⟩
  intro T hT
  have hfull := kept_bounds (F := F) p e T hpos (fun j => (hp j).2.2)
    (fun j => (he j).2) hT hr hA hsq hcoords
  let keep := (univ : Finset (Rows (count t) a)).filter (fun j => j.1 ∈ T)
  have hcard : 2 * (keepᶜ.card * Fintype.card Slots) ≤ n :=
    kept_card (n := n) a Slots T hT hc
  specialize hkeep keep
  rw [Finset.card_compl] at hcard
  obtain ⟨r,hr'⟩ := hkeep (by
    let : DecidableEq (Rows (count t) a) := fun a b => Classical.propDecidable (a = b)
    rw [Finset.card_compl]
    exact hcard)
  obtain ⟨label,τ,hl,hτ,heq,hneg⟩ :=
    pair_labels (A := G.Ring) f r (fun j s => G.σ j s M) i hi hf hunit hmatch hr'
  refine ⟨hfull.1,hfull.2.1,hfull.2.2,label,τ,hl,hτ,heq,?_⟩
  intro j s hh
  have h := hneg j s hh
  exact ⟨(mem_filter.mp h.1).2,h.2⟩

end EveryGenus37
