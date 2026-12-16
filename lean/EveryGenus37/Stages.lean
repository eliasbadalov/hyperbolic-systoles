import EveryGenus37.Schedule
import EveryGenus37.Field
import EveryGenus37.Primary

open NumberField Module Density Finset
open scoped NumberField
namespace EveryGenus37
open Bounds
set_option exponentiation.threshold 50000

def markAt (p : Fin 2097154 ↪o ℕ) (i : ℕ) : ℕ :=
  if hi : i < 2097154 then p ⟨i,hi⟩ else 0

theorem mark_eq (p : Fin 2097154 ↪o ℕ) (i : ℕ) (h : i < 2097154) :
    markAt p i = p ⟨i,h⟩ := dite_eq_left h

theorem active_inj (p : Fin 2097154 ↪o ℕ) {k : ℕ} (h : k ≤ 2097154) :
    Function.Injective (fun i : Fin k => markAt p i.val) := by
  intro i j he
  dsimp at he
  rw [mark_eq p i (i.isLt.trans_le h),mark_eq p j (j.isLt.trans_le h)] at he
  exact Fin.ext (congrArg (fun z : Fin 2097154 => z.val) (p.injective he))

theorem active_stages {t : ℝ} (l : 28300000 ≤ t) (u : t ≤ 56600000) :
    ∃ (k : Type) (_ : Field k) (_ : NumberField k) (p : Fin 2097154 ↪o ℕ),
      MarkBounds p ∧ IsTotallyReal k ∧ finrank ℚ k = 2 ∧
      (discr k).natAbs ≤ 2^(seedBits t*2) ∧ (∀ i, (primeIdealOf k (p i)).IsPrime) ∧
      ∀ j : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra k K)
        (F : IntermediateField k K),
        IsTotallyReal K ∧ IsTotallyReal F ∧ IsGalois k K ∧ IsGalois k F ∧
        finrank ℚ K = 2^(j+241) ∧ finrank ℚ F = 2^(j+1) ∧ finrank F K = 2^240 ∧
        differentIdeal (𝓞 k) (𝓞 K) = ⊤ ∧
        (discr K).natAbs ≤ 2^(seedBits t * finrank ℚ K) ∧
        (∀ i < count t + 2, MarkedSplit k K (markAt p i) ∧ MarkedSplit k F (markAt p i)) := by
  obtain ⟨a,b,c,d,-⟩ := schedule l u
  obtain ⟨k,kf,kn,S,T,hs,hm,hreal,hk,hδ,hdis,hp,hq,ht⟩ := seed_field_at a b
  let p := S.orderEmbOfFin hs
  let A := (range (count t + 2)).image (markAt p)
  have hsub : A ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    have := (count_bounds l u).2.1
    rw [mark_eq p i (by omega)]
    exact S.orderEmbOfFin_mem hs _
  have hcard : A.card ≤ count t + 2 := card_image_le.trans (card_range _).le
  refine ⟨k,kf,kn,p,hm,hreal,hk,hδ, fun i => (hp _ (S.orderEmbOfFin_mem hs i)).2.2,
    fun j => ?_⟩
  obtain ⟨K,Kf,Kn,Ka,F,hr,hfr,hg,hfg,hn,hf,hrk,hD,hb,hsp⟩ :=
    split_at (d := seedSize t - 3) k hk c hδ A T (Disjoint.mono_left hsub hdis)
      (fun x hx => hp x (hsub hx)) hq (by omega) (by omega) j
  exact ⟨K,Kf,Kn,Ka,F,hr,hfr,hg,hfg,hn,hf,hrk,hD,hb,
    fun i hi => hsp _ (mem_image_of_mem _ (mem_range.mpr hi))⟩

end EveryGenus37
