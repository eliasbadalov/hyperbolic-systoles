import EveryGenus37.Realize
import EveryGenus37.TraceLevel

/-! The local gap for an explicit simultaneous signed level, from its
factorization, retained split rows, sign pairs and positive detector. -/

namespace EveryGenus37.Trace

open Density.Quat NumberField

variable {F K : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Field K] [NumberField K] [IsTotallyReal K] [Algebra F K] [FiniteDimensional F K]
    {σ₀ : K →+* ℂ} {b : 𝓞 K}

theorem arithmetic_gap {ι : Type} [Fintype ι] {J : ℕ} {R κ : Type*}
    [Fintype R] [Fintype κ] [Nonempty κ]
    (s : Signature σ₀ (-1) b)
    (Q : ι → Ideal (𝓞 K)) [∀ i, (Q i).IsMaximal] (hQ : Function.Injective Q)
    (ho : ∀ i, (2 : 𝓞 K) ∉ Q i)
    (v e : ι → ℕ) (label : ι → Option (Fin J))
    (hl : ∀ a, ∃ i, label i = some a)
    (he : ∀ i, label i ≠ none → e i ≠ 0)
    (hv : ∀ i, label i ≠ none → v i = 0)
    {M : 𝓞 K} (hM0 : M ≠ 0) (hM : Ideal.span {M} = ∏ i, Q i ^ v i)
    (C : 𝓞 F) (P : R → Ideal (𝓞 F)) [∀ j, (P j).IsMaximal] (m : R → ℕ)
    (hc : Pairwise (fun i j => IsCoprime (P i ^ m i) (P j ^ m j)))
    (hC : Ideal.span {C ^ 2} = ∏ j, P j ^ m j)
    (σ : ∀ j, κ → 𝓞 K →+* (𝓞 F) ⧸ (P j ^ m j))
    (hs : ∀ j, SplitSlots (P j) (m j) (σ j))
    (u : R → κ → ι)
    (hk : ∀ j i, RingHom.ker (σ j i) = Q (u j i) ^ (2 * e (u j i)))
    (τ : R → κ → κ) (ht : ∀ j, Function.Involutive (τ j))
    (hpairs : ∀ j i, label (u j (τ j i)) = label (u j i))
    (hn : ∀ j i, label (u j i) ≠ none →
      τ j i ≠ i ∧ IsUnit (σ j i M) ∧ σ j (τ j i) M ^ 2 = -(σ j i M ^ 2))
    (D : Ideal (𝓞 F)) [D.IsMaximal] (r : ℕ) (hr : r ≠ 0)
    (δ : κ → 𝓞 K →+* (𝓞 F) ⧸ (D ^ r))
    (hd : SplitSlots D r δ) (hu : ∀ i, IsUnit (δ i M))
    (w : κ → ι) (hwl : ∀ i, label (w i) = none) (hwe : ∀ i, e (w i) ≠ 0)
    (hwk : ∀ i, (Q (w i) ^ (v (w i) + e (w i))) ^ 2 ≤ RingHom.ker (δ i))
    (hCD : C ∉ D) {p : ℕ} [CharP ((𝓞 F) ⧸ D) p] (hp : 6 < p)
    (hf : 40 ≤ Module.finrank ℚ F)
    {d : K} (hdC : d = algebraMap F K (C : F) * (M : K))
    (hden : ∀ ρ : K →+* ℂ, ρ ≠ σ₀ → 4 * (Module.finrank F K : ℝ) ≤ 3 * atReal ρ d ^ 2)
    (hd₀ : 2 ≤ atReal σ₀ d) {L : ℝ} (hL : L ≤ 4 * Real.log (atReal σ₀ d)) :
    LocalGap s J (∏ i, orderCard (Q i) b (v i + e i)) L := by
  let H := orderLevel (fun i => Q i ^ (v i + e i)) b label
  have hpair : Pairwise (fun i j => IsCoprime (Q i) (Q j)) :=
    fun _ _ hij => Ideal.isCoprime_of_isMaximal (hQ.ne hij)
  obtain ⟨a⟩ := ‹Nonempty κ›
  have hne : -1 ∉ H := order_detector_exclusion b ho v (w a) (hwl a) (hwe a)
  refine ⟨ι, inferInstance, fun i => Q i ^ (v i + e i), label,
    finite_level Q (fun i => v i + e i) b, label_nontrivial ho v he hl,
    card_level Q (fun i => v i + e i) b, ?_⟩
  refine order_group_trace s H hne hM0 (fun _ hx => order_dvd hpair hM hv hx)
    C P m hc hC σ hs ?_ D r hr δ hd hu ?_ hCD hp hf hdC hden hd₀ hL
  · exact fun _ hx j => order_slots hpair hM hv hx (u j) (σ j) (hk j) (τ j)
      (ht j) (hpairs j) (hn j)
  · exact fun _ hx i => order_detector hx (w i) (hwl i) (δ i) (hwk i)

end EveryGenus37.Trace
