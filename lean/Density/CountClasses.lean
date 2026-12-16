import Density.UnitIndex

noncomputable section
namespace Density.Norms
open Subgroup

variable {B C W : Type} [CommGroup B] [CommGroup C] [Finite B] [Finite C] [Finite W]

omit [Finite C] [Finite W] in
theorem label_injection (H V : Subgroup C) (f : H → W)
    (hf : ∀ a b : H, f a = f b → a.val * b.val ∈ V) :
    ∃ g : H → V × W, Function.Injective g ∧ ∀ x, (g x).2 = f x := by
  classical
  let r := Function.invFun f
  have hm (x : H) : x.val * (r (f x)).val ∈ V :=
    hf x _ (Function.apply_invFun_apply (f := f) (a := x)).symm
  let g := fun x : H => ((⟨_,hm x⟩ : V),f x)
  refine ⟨g,?_,fun _ => rfl⟩
  intro a b he
  have h : f a = f b := congrArg Prod.snd he
  have ht : a.val * (r (f a)).val = b.val * (r (f b)).val :=
    congrArg (fun t : V × W => t.1.val) he
  rw [h] at ht
  exact Subtype.ext (mul_right_cancel ht)

/-- Comparing the size of the ambiguous class group with the image of
the ideal norm forces both the unit and class obstructions to vanish. -/
theorem count_classes (j : B →* C) (n : C →* B) (delta : C →* C)
    (hn : n.range.index ≤ 2) (hk : delta.range ≤ n.ker)
    (hj : 2 * Nat.card W ≤ Nat.card j.ker)
    (f : delta.ker → W) (hf : ∀ a b : delta.ker, f a = f b → a.val * b.val ∈ j.range) :
    Function.Surjective f ∧ n.ker ≤ delta.range := by
  obtain ⟨g,hi,hg⟩ := label_injection delta.ker j.range f hf
  have h1 : Nat.card delta.ker ≤ Nat.card j.range * Nat.card W := by
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective g hi
  have h2 : Nat.card j.range * Nat.card W * 2 ≤ Nat.card B := by
    rw [← card_ker_mul_card_range j]
    convert Nat.mul_le_mul_right (Nat.card j.range) hj using 1
    ac_rfl
  have h3 : Nat.card B ≤ Nat.card n.range * 2 := by
    exact (n.range.card_mul_index).symm.le.trans (Nat.mul_le_mul_left _ hn)
  have h4 : Nat.card n.range ≤ Nat.card delta.ker := by
    rw [← index_ker,← index_range (f := delta)]
    exact index_antitone hk
  have he : Nat.card j.range * Nat.card W ≤ Nat.card n.range :=
    Nat.le_of_mul_le_mul_right (h2.trans h3) (by decide)
  constructor
  · intro y
    have hcard : Nat.card delta.ker = Nat.card (j.range × W) := by
      rw [Nat.card_prod]
      exact le_antisymm h1 (he.trans h4)
    obtain ⟨x,hx⟩ := (hi.bijective_of_nat_card_le hcard.ge).2 (1,y)
    exact ⟨x,(hg x).symm.trans (congrArg Prod.snd hx)⟩
  · have hidx : delta.range.index = n.ker.index := by
      rw [index_ker,index_range]
      exact le_antisymm (h1.trans he) h4
    exact (eq_of_index_dvd_index hk hidx.dvd).ge

end Density.Norms
