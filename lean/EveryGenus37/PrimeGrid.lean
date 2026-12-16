import EveryGenus37.ActiveRows
import EveryGenus37.BoundsDepth

open NumberField Module Finset Density
open scoped NumberField Classical
namespace EveryGenus37

abbrev Slots := Fin (2^240)
abbrev Rows (c a : ℕ) := Fin c × Fin a

/-- A record of prime ideals, their factorizations and explicit residue
homomorphisms. No quaternion, sample, group or surface data occur here. -/
structure PrimeGrid (F K : Type) [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] {c : ℕ} (a : ℕ) (p e : Fin c → ℕ) (q : ℕ) where
  P : Fin c → Fin a → Ideal (𝓞 F)
  Q : Rows c a → Slots → Ideal (𝓞 K)
  D : Ideal (𝓞 F)
  d : Slots → Ideal (𝓞 K)
  σ : ∀ j : Rows c a, Slots → 𝓞 K →+* (𝓞 F ⧸ (P j.1 j.2)^(2*e j.1))
  δ : Slots → 𝓞 K →+* (𝓞 F ⧸ D^1)
  sepP : Function.Injective (fun j : Rows c a => P j.1 j.2)
  sepQ : Function.Injective (fun z : Rows c a × Slots => Q z.1 z.2)
  sepd : Function.Injective d
  base : ∀ i j, (P i j).IsMaximal ∧ (p i : 𝓞 F) ∈ P i j ∧ (P i j).absNorm = p i ^ 2
  top : ∀ j i, (Q j i).IsMaximal ∧ (p j.1 : 𝓞 K) ∈ Q j i ∧ (Q j i).absNorm = p j.1 ^ 2
  detector : D.IsMaximal ∧ (q : 𝓞 F) ∈ D
  above : ∀ i, (d i).IsMaximal ∧ (q : 𝓞 K) ∈ d i ∧ (d i).absNorm = q ^ 2
  bottom_prod : ∀ l, ∏ j, P l j = primeIdealOf F (p l)
  split : ∀ j : Rows c a, Trace.SplitSlots (P j.1 j.2) (2*e j.1) (σ j)
  ker : ∀ j i, RingHom.ker (σ j i) = Q j i ^ (2*e j.1)
  onto : ∀ j i, Function.Surjective (σ j i)
  cop : ∀ j, Pairwise (fun i l => IsCoprime (RingHom.ker (σ j i)) (RingHom.ker (σ j l)))
  splitD : Trace.SplitSlots D 1 δ
  kerD : ∀ i, RingHom.ker (δ i) = d i

theorem grid_exists {k K : Type} [Field k] [Field K] [NumberField k] [NumberField K]
    [Algebra k K] (F : IntermediateField k K) (hk : finrank ℚ k = 2)
    (hd : finrank F K = 2^240) {c : ℕ} {p : Fin c → ℕ} (e : Fin c → ℕ) {q : ℕ}
    (inj : Function.Injective p) (hp : ∀ i, (p i).Prime) (hq : q.Prime)
    (marks : ∀ x, (x = q ∨ ∃ i, x = p i) → (primeIdealOf k x).IsPrime ∧
      MarkedSplit k K x ∧ MarkedSplit k F x) :
    Nonempty (PrimeGrid F K (finrank k F) p e q) := by
  have hb : 2 * finrank k F = finrank ℚ F := by rw [← finrank_mul_finrank ℚ k F,hk]
  have hr (i) := marks (p i) (.inr ⟨i,rfl⟩)
  obtain ⟨P,hP,hbase,hf⟩ := active_bottom inj hp hk (fun i => (hr i).1)
    (fun i => (hr i).2.2) hb
  let B := fun j : Rows c (finrank k F) => P j.1 j.2
  have hm (j : Rows c (finrank k F)) : (B j).IsMaximal := (hbase _ _).1
  have ho (j : Rows c (finrank k F)) : (B j).LiesOver (primeIdealOf k (p j.1)) :=
    (hbase _ _).2.1
  obtain ⟨Q,σ,hQ,ht,hσ,hker,honto,hcop⟩ :=
    active_top (p := fun j : Rows c (finrank k F) => p j.1) B
      (fun j => (hbase j.1 j.2).2.2.1) hP (fun j => (hbase j.1 j.2).2.2.2)
      (fun j => (hr j.1).2.1) hd (fun j => 2*e j.1)
  obtain ⟨hi,hs,hf'⟩ := marks q (.inl rfl)
  obtain ⟨D,d,δ,hD,hqD,hd',hab,hδ,hkδ⟩ := detector_fibre hq hk hi hf' hs hd
  exact ⟨⟨P,Q,D,d,σ,δ,hP,hQ,hd',fun i j => ⟨(hbase i j).1,(hbase i j).2.2⟩,
    ht,⟨hD,hqD⟩,hab,hf,hσ,hker,honto,hcop,hδ,hkδ⟩⟩

end EveryGenus37
