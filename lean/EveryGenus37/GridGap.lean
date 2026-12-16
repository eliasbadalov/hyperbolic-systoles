import EveryGenus37.Chosen
import EveryGenus37.TraceArithmetic
import EveryGenus37.BoundsProducts

open Density Density.Quat NumberField Module Finset
open scoped NumberField Classical
noncomputable section
namespace EveryGenus37
open Bounds Trace

variable {K F : Type} [Field F] [Field K] [NumberField F] [NumberField K]
    [IsTotallyReal K] [IsTotallyReal F] [Algebra F K] [FiniteDimensional F K]
    {a c q : ℕ} {p e : Fin c → ℕ}

theorem gap_for_keep {n g : ℕ} {M b : 𝓞 K} {σ₀ : K →+* ℂ}
    (G : PrimeGrid F K a p e q) (s : Signature σ₀ (-1) b) (hall : Chosen G M σ₀ g n)
    (hp : ∀ i, (p i).Prime) (he : ∀ i, 1 ≤ e i ∧ e i ≤ 2)
    (hq : q.Prime) (hl : 6 < q) (hne : ∀ i, p i ≠ q) (hf : 40 ≤ finrank ℚ F)
    {W : Type} [Fintype W] (A : W ⊕ Slots ⊕ (Rows c a × Slots) → Ideal (𝓞 K))
    [∀ i, (A i).IsMaximal] (v : W ⊕ Slots ⊕ (Rows c a × Slots) → ℕ)
    (hinj : Function.Injective A) (ho : ∀ i, (2 : 𝓞 K) ∉ A i)
    (hA : ∀ j, A (.inr j) = G.family j)
    (hpos : ∀ i, 0 < v i ↔ M ∈ A i) (hprod : Ideal.span {M} = ∏ i, A i ^ v i)
    (T : Finset (Fin c)) (hT : Tᶜ.card ≤ 1) :
    LocalGap s (pairs n (level n g))
      (∏ i, orderCard (A i) b (v i + extraDepth W Slots Slots e T i)) (lengthGoal g) := by
  obtain ⟨hden,hd,hL,label,τ,hlabel,ht,heq,hneg⟩ := hall.2.2.2 T hT
  let C := ((∏ i ∈ T, p i ^ e i : ℕ) : 𝓞 F)
  let lab : W ⊕ Slots ⊕ (Rows c a × Slots) → Option (Fin (pairs n (level n g))) :=
    Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (fun z => label z.1 z.2))
  let row : T × Fin a → Rows c a := fun j => (j.1.val,j.2)
  let P (j : T × Fin a) := G.P j.1 j.2
  have hm (j) : (P j).IsMaximal := (G.base _ _).1
  have sep : Function.Injective P := by
    intro x y h
    have eq : row x = row y := G.sepP h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (fun z : Rows c a => z.2) eq)
  have hD := G.detector.1
  have hchar := char_of_mem hq G.D G.detector.2
  have hCD : C ∉ G.D := by
    apply Tower.away_nat hq G.D G.detector.2
    intro h
    obtain ⟨i,-,hi⟩ := (hq.prime.dvd_finsetProd_iff (fun i => p i ^ e i)).mp h
    exact hne i ((Nat.prime_dvd_prime_iff_eq hq (hp i)).mp (hq.dvd_of_dvd_pow hi)).symm
  refine arithmetic_gap s A hinj ho v (extraDepth W Slots Slots e T) lab ?_ ?_ ?_
    hall.1 hprod C P (fun j => 2 * e j.1) ?_ (marked_square G.P p e T G.bottom_prod)
    (fun j => G.σ (row j)) (fun j => G.split (row j))
    (fun j i => .inr (.inr (row j,i))) ?_ (fun j => τ (row j)) (fun j => ht (row j))
    (fun j => heq (row j)) (fun j i h => (hneg (row j) i h).2) G.D 1 one_ne_zero G.δ
    G.splitD ?_ (fun i => .inr (.inl i)) (fun _ => rfl) (fun _ => one_ne_zero)
    ?_ hCD hl hf rfl hden hd hL
  · intro a
    obtain ⟨j,i,h⟩ := hlabel a
    exact ⟨.inr (.inr (j,i)),h⟩
  · rintro (w|i|⟨j,i⟩) h
    · exact (h rfl).elim
    · exact (h rfl).elim
    · change (if j.1 ∈ T then e j.1 else 0) ≠ 0
      rw [ite_eq_left (hneg j i h).1]
      exact Nat.ne_of_gt (he j.1).1
  · rintro (w|i|⟨j,i⟩) h
    · exact (h rfl).elim
    · exact (h rfl).elim
    · have hnt : Nontrivial (G.Ring j) :=
        Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (G.base j.1 j.2).1.ne_top
          (Ideal.pow_le_self (by have := (he j.1).1; omega)))
      refine unit_forces_zero (m := 2 * e j.1) (hpos _) ?_ (hneg j i h).2.2.1
      rw [hA]
      exact G.ker j i
  · exact fun _ _ hij => (Ideal.isCoprime_of_isMaximal (sep.ne hij)).pow
  · intro j i
    rw [hA]
    change RingHom.ker (G.σ (row j) i) =
      G.Q (row j) i ^ (2 * if j.1.val ∈ T then e j.1 else 0)
    rw [ite_eq_left j.1.property]
    exact G.ker _ _
  · intro i
    rw [conditioned_detector G.δ G.kerD hall.2.1]
    exact isUnit_one
  · intro i
    rw [hA,G.kerD]
    exact le_trans (Ideal.pow_le_self (by decide : 2 ≠ 0))
      (Ideal.pow_le_self (Nat.succ_ne_zero _))

end EveryGenus37
