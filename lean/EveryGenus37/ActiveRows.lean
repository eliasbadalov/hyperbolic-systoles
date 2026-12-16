import EveryGenus37.MarkFactors
import EveryGenus37.BoundsRows

open NumberField Module Density Finset
open scoped NumberField Classical
namespace EveryGenus37
open Trace Bounds

variable {k F K : Type} [Field k] [Field F] [Field K]
    [NumberField k] [NumberField F] [NumberField K]
    [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]

/-- Number the primes of F over every active rational prime. Their
product over one row is exactly (p), without any multiplicity. -/
theorem active_bottom {c a : ℕ} {p : Fin c → ℕ} (inj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (hk : finrank ℚ k = 2)
    (hi : ∀ i, (primeIdealOf k (p i)).IsPrime) (hs : ∀ i, MarkedSplit k F (p i))
    (ha : 2 * a = finrank ℚ F) :
    ∃ P : Fin c → Fin a → Ideal (𝓞 F),
      Function.Injective (fun j : Fin c × Fin a => P j.1 j.2) ∧
      (∀ i j, (P i j).IsMaximal ∧ (P i j).LiesOver (primeIdealOf k (p i)) ∧
        (p i : 𝓞 F) ∈ P i j ∧ (P i j).absNorm = p i ^ 2) ∧
      (∀ i, ∏ j, P i j = primeIdealOf F (p i)) := by
  choose P sep h hf using fun i => bottom_fibre (hp i) hk (hi i) (hs i) ha
  exact ⟨P,distinct_rows inj P sep (fun i j => (h i j).2.2.2),h,hf⟩

/-- The slot type is common across all rows. All kernels, including the
ones used in the box distribution, are explicit powers of top primes. -/
theorem active_top {R : Type} {p : R → ℕ} (P : R → Ideal (𝓞 F))
    [∀ i, (P i).IsMaximal] [∀ i, (P i).LiesOver (primeIdealOf k (p i))]
    (hp : ∀ i, (p i : 𝓞 F) ∈ P i)
    (inj : Function.Injective P) (hn : ∀ i, (P i).absNorm = p i ^ 2)
    (hs : ∀ i, MarkedSplit k K (p i)) (hd : finrank F K = 2^240) (m : R → ℕ) :
    ∃ (Q : R → Fin (2^240) → Ideal (𝓞 K))
      (σ : ∀ j, Fin (2^240) → 𝓞 K →+* (𝓞 F ⧸ (P j)^m j)),
      Function.Injective (fun z : R × Fin (2^240) => Q z.1 z.2) ∧
      (∀ j i, (Q j i).IsMaximal ∧ (p j : 𝓞 K) ∈ Q j i ∧ (Q j i).absNorm = p j ^ 2) ∧
      (∀ j, SplitSlots (P j) (m j) (σ j)) ∧
      (∀ j i, RingHom.ker (σ j i) = Q j i ^ m j) ∧
      (∀ j i, Function.Surjective (σ j i)) ∧
      ∀ j, Pairwise (fun i l => IsCoprime (RingHom.ker (σ j i)) (RingHom.ker (σ j l))) := by
  choose Q hQ hslot hmaps using fun j => fibre_maps (hs j) (P j) (hn j) hd
  choose σ hσ hk' hsur hcop using fun j => hmaps j (m j)
  refine ⟨Q,σ,unique_below P Q inj hQ (fun j i => (hslot j i).2.1),?_,hσ,hk',hsur,hcop⟩
  intro j i
  have : (Q j i).LiesOver (P j) := (hslot j i).2.1
  refine ⟨(hslot j i).1,?_,(hslot j i).2.2⟩
  rw [← map_natCast (algebraMap (𝓞 F) (𝓞 K)),← Ideal.mem_of_liesOver (Q j i) (P j)]
  exact hp j

theorem detector_fibre {q : ℕ} (hq : q.Prime)
    (hk : finrank ℚ k = 2) (hi : (primeIdealOf k q).IsPrime)
    (hs : MarkedSplit k F q) (ht : MarkedSplit k K q) (hd : finrank F K = 2^240) :
    ∃ (D : Ideal (𝓞 F)) (d : Fin (2^240) → Ideal (𝓞 K))
      (δ : Fin (2^240) → 𝓞 K →+* (𝓞 F ⧸ D^1)),
      D.IsMaximal ∧ (q : 𝓞 F) ∈ D ∧ Function.Injective d ∧
      (∀ i, (d i).IsMaximal ∧ (q : 𝓞 K) ∈ d i ∧ (d i).absNorm = q^2) ∧
      SplitSlots D 1 δ ∧ (∀ i, RingHom.ker (δ i) = d i) := by
  let A := primeIdealOf k q
  have h₀ : A ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hmax : A.IsMaximal := hi.isMaximal h₀
  obtain ⟨D,hD,hov⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) A
  have hm : (q : 𝓞 F) ∈ D := by
    rw [← map_natCast (algebraMap (𝓞 k) (𝓞 F)),← Ideal.mem_of_liesOver D A]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hn : D.absNorm = q^2 := by
    rw [← Ideal.absNorm_pow_inertiaDeg A D,(hs D hD hov).2,pow_one]
    unfold A primeIdealOf
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,hk]
  obtain ⟨d,hdi,hds,hmap⟩ := fibre_maps ht D hn hd
  obtain ⟨δ,hδ,hker,-,-⟩ := hmap 1
  refine ⟨D,d,δ,hD,hm,hdi,?_,hδ,fun i => (hker i).trans (pow_one _)⟩
  intro i
  have : (d i).LiesOver D := (hds i).2.1
  refine ⟨(hds i).1,?_,(hds i).2.2⟩
  rw [← map_natCast (algebraMap (𝓞 F) (𝓞 K)),← Ideal.mem_of_liesOver (d i) D]
  exact hm

end EveryGenus37
