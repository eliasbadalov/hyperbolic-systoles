import EveryGenus37.Ledger
import EveryGenus37.Seam
import EveryGenus37.BoundsReal
import Transfer.AreaStep

open Density Filter Finset
open scoped UpperHalfPlane
noncomputable section
namespace EveryGenus37

/-- A degree d cover of a donor, with the lower bound on every loop
inherited from the very same marked group. -/
theorem cover_at {A : ℕ} {L : ℝ} (ha : 0 < A) (hl : 0 < L)
    (X : Surface (A+1)) (hX : L ≤ sys X) (d : ℕ) (hd : 0 < d) :
    ∃ Y : Surface (d*A+1), L ≤ sys Y := by
  have hp : 2 ≤ A+1 := by omega
  obtain ⟨Y,_,hY⟩ := Transfer.cyclic_cover surface_area X
    (Transfer.area_of_marked Transfer.sewn_area hp X) (Transfer.region X) hp hl hX d hd
  exact ⟨Y,hY⟩

theorem attach (sew : SlitSewing) {k p : ℕ} {L : ℝ} (hl : 0 < L)
    (s : Fin k → ℕ) (hs : ∀ i, 2 ≤ s i)
    (h : ∀ i, ∃ X : Surface (s i), L ≤ sys X)
    (hp : 2 ≤ p) (Z : Surface p) (hz : L ≤ sys Z) :
    ∃ Y : Surface (p + ∑ i, s i), L ≤ sys Y := by
  induction k generalizing p with
  | zero =>
    have eq : (∑ i : Fin 0, s i) = 0 := by simp
    rw [eq,add_zero]
    exact ⟨Z,hz⟩
  | succ k ih =>
    obtain ⟨X,hx⟩ := h 0
    obtain ⟨W,hw⟩ := single_slit sew hp (hs 0) hl Z X hz hx
    rw [Fin.sum_univ_succ,← add_assoc]
    exact ih (fun i => s i.succ) (fun i => hs i.succ) (fun i => h i.succ) (by omega) W hw

/-- Geometric use of the exact gcd ledger. No lower size bound on an
ancillary donor is required, since it gets just one seam. -/
theorem assemble (sew : SlitSewing) {k g A : ℕ}
    (hg : 2 ≤ g) (place : PlacementAt g)
    (B U : Fin k → ℕ) (ha : 0 < A) (factor : ∀ i, B i * U i = A)
    (budget : 4 * ((k+2)*A+k+2) ≤ g)
    (small : (common A B : ℝ) ≤ (g : ℝ) ^ (2 - Bounds.alpha - 1/10000))
    (anchor : ∃ X : Surface (A+1), lengthGoal g ≤ sys X)
    (deletions : ∀ i, ∃ X : Surface (B i+1), lengthGoal g ≤ sys X) :
    ∃ X : Surface g, lengthGoal g ≤ sys X := by
  obtain ⟨d,a,b,r,_,hr,hd,_,hap,hab,_,hga,hgb,he⟩ := allocation B U ha factor budget
  have hbp := hap.trans_le hab
  have h1 : 2 ≤ a*A+1 := by have := Nat.mul_pos hap ha; omega
  have h2 : 2 ≤ b*A+1 := by have := Nat.mul_pos hbp ha; omega
  have hl := length_pos hg
  obtain ⟨W,hw⟩ := anchor
  obtain ⟨X,hx⟩ := cover_at ha hl W hw a hap
  obtain ⟨Y,hy⟩ := cover_at ha hl W hw b hbp
  have hr' : (r : ℝ) < (g : ℝ) ^ (2 - Bounds.alpha - 1/10000) :=
    lt_of_lt_of_le (by exact_mod_cast hr) small
  obtain ⟨u,v,huv⟩ := place h1 h2 hga hgb hr' X Y hx hy
  obtain ⟨Z,hz⟩ := sew h1 h2 hl X Y hx hy u v huv
  have hb (i) : 0 < B i := Nat.pos_of_ne_zero (by
    intro h0
    have hh := factor i
    rw [h0,zero_mul] at hh
    omega)
  have ps (i) : 2 ≤ d i * B i + 1 := by have := Nat.mul_pos (hd i).1 (hb i); omega
  have donors (i) : ∃ V : Surface (d i*B i+1), lengthGoal g ≤ sys V := by
    obtain ⟨V,hV⟩ := deletions i
    exact cover_at (hb i) hl V hV _ (hd i).1
  have final := attach sew hl (fun i => d i*B i+1) ps donors (by omega) Z hz
  rw [← he] at final
  exact final

/-- Target-dependent native quotient supply. This is an input to the
conditional reduction, including *all* single-row deletions. -/
def NativeAt (g : ℕ) : Prop :=
  ∃ (n k A : ℕ) (B U : Fin k → ℕ),
    0 < n ∧ k ≤ 2097152 ∧ 0 < A ∧ (∀ i, B i * U i = A) ∧
    Bounds.level n g ≤ 56600000 ∧
    Bounds.bits n A ≤ (3 - Bounds.kappa) * Bounds.level n g - 5000 ∧
    Bounds.bits n (common A B) ≤ Bounds.gcdGoal (Bounds.level n g) ∧
    (∃ X : Surface (A+1), lengthGoal g ≤ sys X) ∧
    ∀ i, ∃ X : Surface (B i+1), lengthGoal g ≤ sys X

theorem target_of_inputs (native : ∀ᶠ g : ℕ in atTop, NativeAt g)
    (place : ∀ᶠ g : ℕ in atTop, PlacementAt g) (sew : SlitSewing) : Target := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (native.and place)
  refine ⟨N,fun g hg => ?_⟩
  have hg2 : 2 ≤ g.toNat := by omega
  obtain ⟨⟨n,k,A,B,U,hn,hk,ha,fac,hu,high,small,anchor,del⟩,hp⟩ :=
    hN g.toNat (by omega)
  have hh : 0 < common A B := Nat.gcd_pos_of_pos_left _ ha
  have room := Bounds.anchor_room hn hk ha (by omega : 0 < g.toNat) high
  have bound := Bounds.gcd_power hn (by positivity : (0:ℝ) < g.toNat)
    (by positivity : (0:ℝ) < common A B) hu small
  obtain ⟨X,hX⟩ := assemble sew hg2 hp B U ha fac room bound anchor del
  refine ⟨X,?_⟩
  have hc : (g.toNat : ℝ) = (g : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ g))
  unfold lengthGoal Bounds.alpha at hX
  rw [hc] at hX
  linarith

end EveryGenus37
