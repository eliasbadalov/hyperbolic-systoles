import EveryGenus37.PrimeGrid

open NumberField Module Density Finset
open scoped NumberField Classical
noncomputable section
namespace EveryGenus37
open Bounds
namespace PrimeGrid

variable {K F : Type} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]
    {c a q : ℕ} {p e : Fin c → ℕ} (G : PrimeGrid F K a p e q)

abbrev Ring (j : Rows c a) := (𝓞 F ⧸ (G.P j.1 j.2)^(2*e j.1))

theorem finite_ring (j : Rows c a) : Finite (G.Ring j) := by
  have hm := (G.base j.1 j.2).1
  have hn := Ideal.IsMaximal.ne_bot_of_isIntegral_int (G.P j.1 j.2)
  exact (Ideal.absNorm_ne_zero_iff _).mp
    (mt Ideal.absNorm_eq_zero_iff.mp (pow_ne_zero (2*e j.1) hn))

theorem ring_data [∀ j, Fintype (G.Ring j)]
    (hp : ∀ i, (p i).Prime ∧ 2^16 < p i ∧ p i < 2^27)
    (he : ∀ i, 1 ≤ e i ∧ e i ≤ 2) (j : Rows c a) : RingBounds (G.Ring j) := by
  obtain ⟨hm,hm',hn⟩ := G.base j.1 j.2
  obtain ⟨h,hl,hu⟩ := hp j.1
  have h₂ : (2 : 𝓞 F) ∉ G.P j.1 j.2 := by
    simpa using Tower.away_nat h _ hm' (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
  exact ring_bounds _ h hn h₂ hl.le hu.le (he j.1).1 (he j.1).2

theorem coprime_marks (hp : ∀ i, (p i).Prime ∧ 2^16 < p i ∧ p i < 2^27)
    (hq : q.Prime) (hne : ∀ i, p i ≠ q) (j : Rows c a) (i : Slots) :
    IsCoprime (conditioning G.d) (RingHom.ker (G.σ j i)) := by
  have hm (l) := (G.above l).1
  have ht := (G.top j i).1
  rw [G.ker]
  exact conditioning_coprime (hp j.1).1 (by have := (hp j.1).2.1; omega)
    hq (hne j.1) (fun l => (G.above l).2.1) _ (G.top j i).2.1 _

abbrev family : Slots ⊕ (Rows c a × Slots) → Ideal (𝓞 K) :=
  Sum.elim G.d (fun z => G.Q z.1 z.2)

theorem family_injective (hne : ∀ i, p i ≠ q) : Function.Injective G.family := by
  have dis (j : Rows c a) (i l : Slots) : G.Q j i ≠ G.d l := by
    intro he
    have h := (G.top j i).2.2.symm.trans ((congrArg Ideal.absNorm he).trans (G.above l).2.2)
    exact hne j.1 (Nat.pow_left_injective (by decide : 2 ≠ 0) h)
  rintro (i|z) (l|w) eq
  · exact congrArg Sum.inl (G.sepd eq)
  · exact (dis w.1 w.2 i eq.symm).elim
  · exact (dis z.1 z.2 l eq).elim
  · exact congrArg Sum.inr (G.sepQ eq)

theorem family_max (i) : (G.family i).IsMaximal := by
  cases i with
  | inl l => exact (G.above l).1
  | inr z => exact (G.top z.1 z.2).1

theorem family_odd (hp : ∀ i, (p i).Prime ∧ 2^16 < p i ∧ p i < 2^27)
    (hq : q.Prime) (hl : 2^16 < q) (i) : (2 : 𝓞 K) ∉ G.family i := by
  have hm := G.family_max i
  cases i with
  | inl l =>
    have h := Tower.away_nat hq (G.family (.inl l)) (G.above l).2.1
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
    simpa only [Nat.cast_ofNat] using h
  | inr z =>
    obtain ⟨hpr,hlo,-⟩ := hp z.1.1
    have h := Tower.away_nat hpr (G.family (.inr z)) (G.top z.1 z.2).2.1
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
    simpa only [Nat.cast_ofNat] using h

theorem top_product (hp : ∀ i, (p i).Prime) (hc : 2*(a*Fintype.card Slots) = finrank ℚ K)
    (l : Fin c) : (∏ j, ∏ i, G.Q (l,j) i) = primeIdealOf K (p l) := by
  let B (z : Fin a × Slots) := G.Q (l,z.1) z.2
  have hm (z : Fin a × Slots) : (B z).IsMaximal := (G.top (l,z.1) z.2).1
  have hinj : Function.Injective B := by
    intro x y he
    have h := @G.sepQ ((l,x.1),x.2) ((l,y.1),y.2) he
    exact congrArg (fun z : Rows c a × Slots => (z.1.2,z.2)) h
  have hB := product_complete (hp l) B hinj (fun z => (G.top (l,z.1) z.2).2.1)
    (fun z => (G.top (l,z.1) z.2).2.2) (by rwa [Fintype.card_prod,Fintype.card_fin])
  rw [Fintype.prod_prod_type] at hB
  exact hB

end PrimeGrid
end EveryGenus37
