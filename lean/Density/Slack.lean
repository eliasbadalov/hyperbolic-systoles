import Density.QuadraticNorms
import Density.FieldSupply

open NumberField Module Finset
open scoped NumberField

namespace Density.Tower

def Dyadic (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L]
    [Algebra k L] : Prop :=
  ∀ Q : Ideal (𝓞 L), Q.IsMaximal → (2:𝓞 L) ∈ Q →
    Q.ramificationIdx (𝓞 k) = 1 ∧ Q.inertiaDeg (𝓞 k) = 1

def Small (k : Type) [Field k] [NumberField k] (S : Finset ℕ) (e : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L),
    IsTotallyReal L ∧ IsGalois k L ∧ finrank k L = 2^e ∧
    differentIdeal (𝓞 k) (𝓞 L) = ⊤ ∧ (∀ p ∈ S, MarkedSplit k L p) ∧ Dyadic k L

def RootsEight (L : Type) [Field L] (T : Finset ℕ) : Prop :=
  ∀ a : ℕ, a % 8 = 1 → (∀ p : ℕ, p.Prime → p ∣ a → p ∈ T) → IsSquare (a:L)

theorem residue_eight (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 2 < p) :
    ∃ A : Finset (Finset ℕ), 2^T.card ≤ A.card * 4 ∧ (∀ s ∈ A, s ⊆ T) ∧
      ∀ s ∈ A, ∀ t ∈ A, (factor s * factor t) % 8 = 1 := by
  obtain ⟨A,hA,hsub,hprod⟩ := residue_class T hp
  let a := A.filter fun s => factor s % 8 < 4
  let b := A.filter fun s => ¬ factor s % 8 < 4
  have hsum : a.card + b.card = A.card := card_filter_add_card_filter_not (s := A) (fun s => factor s % 8 < 4)
  have same (s t : Finset ℕ) (hs : s ∈ A) (ht : t ∈ A)
      (he : factor s % 8 < 4 ↔ factor t % 8 < 4) : (factor s * factor t) % 8 = 1 := by
    have hh := hprod s hs t ht
    rw [Nat.mul_mod] at hh ⊢
    have step : ∀ x y : Fin 8, (x.val < 4 ↔ y.val < 4) →
        (x.val % 4 * (y.val % 4)) % 4 = 1 → (x.val * y.val) % 8 = 1 := by decide
    exact step ⟨factor s % 8,Nat.mod_lt _ (by decide)⟩ ⟨factor t % 8,Nat.mod_lt _ (by decide)⟩ he (by
      dsimp; rwa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8),Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)])
  by_cases h : b.card ≤ a.card
  · refine ⟨a,by omega,fun _ hs => hsub _ (mem_filter.mp hs).1,?_⟩
    intro s hs t ht
    exact same _ _ (mem_filter.mp hs).1 (mem_filter.mp ht).1
      (iff_of_true (mem_filter.mp hs).2 (mem_filter.mp ht).2)
  · refine ⟨b,by omega,fun _ hs => hsub _ (mem_filter.mp hs).1,?_⟩
    intro s hs t ht
    exact same _ _ (mem_filter.mp hs).1 (mem_filter.mp ht).1
      (iff_of_false (mem_filter.mp hs).2 (mem_filter.mp ht).2)

theorem generators_eight (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L]
    [Algebra k L] [IsGalois k L] (hk : finrank ℚ k = 2)
    (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 2 < p)
    (hr : RootsEight L T) : T.card ≤ GS.generators (L ≃ₐ[k] L) + 3 := by
  obtain ⟨A,hA,hsub,hprod⟩ := residue_eight T hp
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < A.card by
    have := Nat.two_pow_pos T.card
    omega)
  have : Nonempty A := ⟨⟨t,ht⟩⟩
  have hpr (s : Finset ℕ) (hs : s ∈ A) (p : ℕ) (h : p ∈ s) := (hp p (hsub s hs h)).1
  have hn (s : Finset ℕ) (hs : s ∈ A) : factor s ≠ 0 :=
    prod_ne_zero_iff.mpr fun p h => (hpr s hs p h).ne_zero
  have hc := roots_count k L hk (fun s : A => factor s.val * factor t)
    (fun s => mul_ne_zero (hn _ s.property) (hn _ ht)) (fun s => by
      apply hr _ (hprod _ s.property _ ht)
      intro p hq hd
      rcases hq.dvd_mul.mp hd with h|h
      · exact hsub _ s.property (factor_prime (hpr _ s.property) hq h)
      · exact hsub _ ht (factor_prime (hpr _ ht) hq h))
    (fun i j hij => by
      have h := cancel_square (hn t ht) hij
      apply Subtype.ext
      exact Subset.antisymm (factor_inclusion (hpr _ i.property) (hpr _ j.property) h)
        (factor_inclusion (hpr _ j.property) (hpr _ i.property) (by rw [mul_comm]; exact h)))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [show GS.generators (L ≃ₐ[k] L)+3 = (GS.generators (L ≃ₐ[k] L)+1)+2 by omega,
    pow_add _ _ 2,show 2^2 = (4:ℕ) by decide]
  exact hA.trans (Nat.mul_le_mul_right _ hc)

theorem slack_obstruction {G : Type} [Group G] [Finite G] {d r : ℕ}
    (p : GS.Presentation (GS.aug G) d r) (hd : 22000 ≤ d+3) (hr : r ≤ U+500026) : False := by
  have h := GS.finite_group_bound p (by omega)
  have hl := Nat.pow_le_pow_left (show 21997 ≤ d by omega) 2
  rw [U_eq] at hr
  omega

end Density.Tower
