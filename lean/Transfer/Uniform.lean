import Transfer.Cost
import Transfer.Prepare
import Transfer.Cover

open Real Filter Density
open scoped UpperHalfPlane
namespace Transfer

noncomputable def upperLength (g : ℕ) := (4/3 + 1/390000) * log g
noncomputable def middleLength (g : ℕ) := (4/3 + 1/395000) * log g
noncomputable def lowerLength (g : ℕ) := (4/5) * log g

/-- Hypotheses on the downstairs surface and the actual subgroup
whose covering is to be repeated on both sides of a sewn circle. -/
def DoubleConstruction (g : ℕ) : Prop :=
  ∀ (h d : ℕ), 0 < h → 0 < d → exp (3/5 * log g) ≤ h →
    ∀ X : Surface (h+1), lowerLength g ≤ sys X →
    ∀ H : Subgroup X.Γ, H.index = d →
      (∀ γ : H.map X.Γ.subtype, γ ≠ 1 → ∀ z : ℍ, upperLength g ≤ dist z (γ • z)) →
      ∃ Y : Surface (2*(d*h) + d + 1), middleLength g ≤ sys Y

/-- The actual levels needed at one target. There is no dependence
on a claim about the distribution of the original subsequence. -/
structure Blocks (g n m B : ℕ) where
  base : 0 < B
  lower : 2035948124039 * Density.scale n ≤ log B
  upper : log B ≤ 2035948124040 * Density.scale n
  main : ∀ (i : Fin (m+1)) (a : ℕ), 0 < a →
    ∃ X : Surface (a * (B * (radix n^i.val * cofactor n i)) + 1),
      upperLength g ≤ sys X
  pairs : ∀ i : Fin 460000000000,
    ∃ X : Surface (B * radix n^(m-i.val) + 1), lowerLength g ≤ sys X ∧
    ∃ H : Subgroup X.Γ, H.index = radix n^i.val ∧
      ∀ γ : H.map X.Γ.subtype, γ ≠ 1 → ∀ z : ℍ, upperLength g ≤ dist z (γ • z)

variable {g n m B : ℕ}

theorem Window.low_size (w : Window g n m) (hb : 0 < B)
    (hl : 2035948124039 * scale n ≤ log B) (i : Fin 460000000000) :
    exp (3/5 * log g) ≤ ((B * radix n^(m-i.val) : ℕ) : ℝ) := by
  unfold radix
  push_cast
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [w.low,w.charge i.isLt.le,hl,scale_pos w.positive]

theorem Window.piece (w : Window g n m) (hb : 0 < B)
    (hl : 2035948124039 * scale n ≤ log B) {N : ℕ} (hN : B * radix n^m ≤ N)
    (hx : ∃ X : Surface (N+1), middleLength g ≤ sys X) :
    Piece g (middleLength g) (N+1) := by
  have hp : 0 < B * radix n^m := by unfold radix; positivity
  refine ⟨by omega,?_,hx⟩
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact (w.main_size hb hl).trans (by unfold radix at hN; exact_mod_cast hN)

theorem blocks_supply (w : Window g n m) (bs : Blocks g n m B) (sew : DoubleConstruction g) :
    Nonempty (Supply g (middleLength g)) := by
  have hp : 0 < radix n := by unfold radix; positivity
  have hb := bs.base
  have hl : middleLength g ≤ upperLength g := by
    have hg := w.genus
    exact mul_le_mul_of_nonneg_right (by norm_num)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ g by omega)))
  have hm (i : Fin (m+1)) (a : ℕ) (ha : 0 < a) :
      Piece g (middleLength g) (a * (B * (radix n^i.val * cofactor n i)) + 1) := by
    obtain ⟨X,hX⟩ := bs.main i a ha
    apply w.piece hb bs.lower _ ⟨X,hl.trans hX⟩
    exact (Nat.mul_le_mul_left B (weight_bounds n i).1).trans (Nat.le_mul_of_pos_left _ ha)
  refine ⟨⟨radix n,B,radix n^m,m,460000000000,hp,hb,
    Window.capacity w.positive hb bs.upper,cofactor n,last_cofactor m n,
    coprime_cofactor n,w.cost hb bs.upper,hm,?_,?_⟩⟩
  · simpa only [Fin.val_last,last_cofactor,mul_one,one_mul] using
      hm (Fin.last m) 1 Nat.one_pos
  · intro i
    obtain ⟨X,hX,H,hH,hup⟩ := bs.pairs i
    have hs := w.low_size hb bs.lower i
    have hh := sew _ _ (by positivity) (pow_pos hp i.val) hs X hX H hH hup
    have hi : i.val ≤ m := by have := w.level_size.1; omega
    rw [mul_left_comm _ B,← pow_add,Nat.add_sub_of_le hi] at hh
    apply w.piece hb bs.lower _ hh
    omega

theorem all_of_blocks (chain : ChainSewing)
    (double : ∀ᶠ g in atTop, DoubleConstruction g)
    (blocks : ∀ᶠ g : ℕ in atTop, ∃ n m B, Window g n m ∧ Nonempty (Blocks g n m B)) :
    AllGenusGain (1/400000) := by
  apply gain_of_supply chain (ε := 1/395000) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [double,blocks] with g hd hb
  obtain ⟨n,m,B,w,⟨bs⟩⟩ := hb
  exact blocks_supply w bs hd

end Transfer
