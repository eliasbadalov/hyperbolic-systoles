import Density.Characters
import Density.Quadratic

noncomputable section
namespace Density.Tower
open Module GS

variable (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L]
  [Algebra k L] [IsGalois k L]

def signChar {m : ℕ} {x : L} (hx : x^2 = m) : chars (L ≃ₐ[k] L) := by
  classical
  let f : (L ≃ₐ[k] L) → F₂ := fun g => if g x = x then 0 else 1
  have hn (g : L ≃ₐ[k] L) (h : g x ≠ x) : g x = -x := by
    apply Or.resolve_left _ h
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,hx,map_natCast]
  refine { toFun := fun g => Multiplicative.ofAdd (f g), map_one' := ?_, map_mul' := ?_ }
  · simp [f]
  intro g h
  change Multiplicative.ofAdd (if g (h x) = x then (0:F₂) else 1) =
    Multiplicative.ofAdd (f g + f h)
  by_cases hh : h x = x
  · simp [hh,f]
  by_cases hg : g x = x
  · have hne : -x ≠ x := fun he => hh ((hn h hh).trans he)
    simp [hn h hh,map_neg,hg,hne,f]
  · have hne : -x ≠ x := fun he => hh ((hn h hh).trans he)
    simp only [hn h hh,map_neg,hn g hg,neg_neg,ite_true,f,ite_eq_right hne]
    decide

theorem same_sign {m n : ℕ} {x y : L} (hx : x^2 = m) (hy : y^2 = n)
    (h : signChar k L hx = signChar k L hy) :
    ∃ a : k, algebraMap k L a = x*y := by
  classical
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro g
  have he := congrArg Multiplicative.toAdd (DFunLike.congr_fun h g)
  change (if g x = x then (0:F₂) else 1) = (if g y = y then 0 else 1) at he
  rw [map_mul]
  have h₁ : g x = x ∨ g x = -x :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,hx,map_natCast])
  have h₂ : g y = y ∨ g y = -y :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,hy,map_natCast])
  by_cases h₃ : g x = x <;> by_cases h₄ : g y = y
  · rw [h₃,h₄]
  · simp [h₃,h₄] at he
  · simp [h₃,h₄] at he
  · rw [h₁.resolve_left h₃,h₂.resolve_left h₄,neg_mul_neg]

theorem class_two (hk : finrank ℚ k = 2) :
    ∃ σ : k ≃ₐ[ℚ] k, ∀ a : k, σ a = a → ∃ b : ℚ, algebraMap ℚ k b = a := by
  let : Algebra.IsQuadraticExtension ℚ k := ⟨hk⟩
  obtain ⟨σ,_,hu⟩ := (Nat.card_eq_two_iff' (1 : k ≃ₐ[ℚ] k)).mp
    ((IsGalois.card_aut_eq_finrank ℚ k).trans hk)
  refine ⟨σ,fun a ha => (IsGalois.mem_range_algebraMap_iff_fixed _).mpr ?_⟩
  intro τ
  by_cases hh : τ = 1
  · rw [hh]; rfl
  rw [hu τ hh,ha]

theorem rational_product {m n : ℕ} {x y : L} (hx : x^2 = m) (hy : y^2 = n)
    (h : ∃ q : ℚ, algebraMap ℚ L q = x*y) : IsSquare (m*n) := by
  obtain ⟨q,hq⟩ := h
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨q,?_⟩
  apply (algebraMap ℚ L).injective
  rw [map_natCast,map_mul,hq,← pow_two,mul_pow,hx,hy,Nat.cast_mul]

theorem roots_count (hk : finrank ℚ k = 2)
    {A : Type} [Finite A] [Nonempty A] (m : A → ℕ) (hm : ∀ i, m i ≠ 0)
    (hs : ∀ i, IsSquare (m i : L))
    (hd : ∀ i j, IsSquare (m i * m j) → i = j) :
    Nat.card A ≤ 2 ^ (generators (L ≃ₐ[k] L) + 1) := by
  classical
  choose x hx using fun i => show ∃ y : L, y^2 = m i by
    obtain ⟨y,hy⟩ := hs i
    exact ⟨y,by rw [pow_two,← hy]⟩
  let χ := fun i => signChar k L (hx i)
  let r := Function.invFun χ
  have hr (i : A) : χ i = χ (r (χ i)) := (Function.apply_invFun_apply (f := χ) (a := i)).symm
  choose a ha using fun i => same_sign k L (hx i) (hx (r (χ i))) (hr i)
  obtain ⟨σ,hσ⟩ := class_two k hk
  have hsq (i : A) : a i ^ 2 = (m i : k) * (m (r (χ i)) : k) := by
    apply (algebraMap k L).injective
    rw [map_pow,ha,mul_pow,hx,hx,map_mul,map_natCast,map_natCast]
  have hneg (i : A) (h : σ (a i) ≠ a i) : σ (a i) = -a i := by
    apply Or.resolve_left _ h
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,hsq,map_mul,map_natCast,map_natCast]
  let f := fun i => (χ i,decide (σ (a i) = a i))
  have hinj : Function.Injective f := by
    intro i j h
    have hχ : χ i = χ j := congrArg Prod.fst h
    have hb : (σ (a i) = a i) ↔ (σ (a j) = a j) := by
      have he : decide (σ (a i) = a i) = decide (σ (a j) = a j) := congrArg Prod.snd h
      simpa using he
    have he : σ (a i * a j) = a i * a j := by
      rw [map_mul]
      by_cases hi : σ (a i) = a i
      · rw [hi,hb.mp hi]
      · rw [hneg i hi,hneg j (mt hb.mpr hi),neg_mul_neg]
    obtain ⟨q,hq⟩ := hσ _ he
    apply hd i j
    apply rational_product L (hx i) (hx j)
    refine ⟨q / (m (r (χ j)) : ℚ),?_⟩
    rw [map_div₀,map_natCast]
    have hq' := congrArg (algebraMap k L) hq
    rw [← IsScalarTower.algebraMap_apply,map_mul,ha,ha,hχ] at hq'
    rw [hq',div_eq_iff (Nat.cast_ne_zero.mpr (hm _)),← hx (r (χ j))]
    ring
  have : Finite (chars (L ≃ₐ[k] L)) :=
    Finite.of_injective (fun f : chars (L ≃ₐ[k] L) => ⇑f) DFunLike.coe_injective
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_prod, show Nat.card Bool = 2 by simp] at h
  rw [pow_succ]
  exact h.trans (Nat.mul_le_mul_right _ chars_card)

end Density.Tower
