import Density.DyadicBits

open NumberField Module
open scoped NumberField Classical
noncomputable section
namespace Density.Tower

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  {S : Finset ℕ}

abbrev Labels (k : Type) [Field k] [NumberField k] (S : Finset ℕ) :=
  ((k →+* ℂ) → Bool) × (Zeta.fiber k 2 → Fin (2^12)) × (S → Bool)

theorem labels_bound (hk : finrank ℚ k = 2) (S : Finset ℕ) :
    Nat.card (Labels k S) ≤ 2^(26+S.card) := by
  obtain ⟨f⟩ := Zeta.prime_slots k Nat.prime_two
  let : Finite (Zeta.fiber k 2) := Finite.of_injective f f.injective
  have h := Nat.card_le_card_of_injective f f.injective
  rw [Nat.card_fin,hk] at h
  unfold Labels
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fun,Nat.card_fin,
    Nat.card_eq_fintype_card (α := k →+* ℂ),Embeddings.card,hk,
    Nat.card_eq_fintype_card (α := S),Fintype.card_coe,show Nat.card Bool = 2 by simp]
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Each integral representative has an even divisor and is a unit
at every place being tested. -/
structure Reduced (k : Type) [Field k] [Algebra k L] (S : Finset ℕ) (a : 𝓞 L) : Prop where
  nonzero : a ≠ 0
  stable : Stable k (a:L)
  ideal : IsSquare (Ideal.span {a})
  avoids : Avoids S a

theorem local_labels [IsGalois k L] [IsTotallyReal L]
    (hk : finrank ℚ k = 2) (hs : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime)
    (hd : Dyadic k L) (hc : ClosedRoots k L S) :
    ∃ code : 𝓞 L → Labels k S, ∀ x y, Reduced k S x → Reduced k S y →
      code x = code y → IsSquare ((x:L)*(y:L)) := by
  obtain ⟨u,hu⟩ := dyadic_bits (S := S) hk hd
  obtain ⟨v,hv⟩ := odd_bits (L := L) hs
  let code : 𝓞 L → Labels k S := fun x => (fun ρ => archBit (x:L) ρ,u x,v x)
  refine ⟨code,fun x y hx hy he => ?_⟩
  have ht := Prod.mk.inj he
  have hm := Prod.mk.inj ht.2
  apply hc (x*y) (hx.stable.mul hy.stable)
    (arch_product hx.stable hy.stable (congrFun ht.1)) _
    (hu x y hx.avoids hy.avoids hx.stable hy.stable hm.1)
    (hv x y hx.avoids hy.avoids hx.stable hy.stable hm.2)
  rw [← Ideal.span_singleton_mul_span_singleton]
  exact hx.ideal.mul hy.ideal

end Density.Tower
