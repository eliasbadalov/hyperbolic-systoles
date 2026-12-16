import EveryGenus37.SlitEdges
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
Endpoint-relative word budgets concatenate and transport under endpoint
identifications. A comparison on any open cover of the upper half-plane
propagates to each metric segment by compact subdivision.
-/

open Set Density
open scoped UpperHalfPlane unitInterval
noncomputable section
namespace EveryGenus37.Slit

variable {S Z : Type*} [TopologicalSpace Z] {J : S → Z} {E : Edges J}

theorem Word.append {m n : ℕ} {x y z : S} {f : Arrow J x y} {g : Arrow J y z} {d e : ℝ}
    (a : Word E m x y f d) (b : Word E n y z g e) :
    Word E (n+m) x z (f.trans g) (d+e) := by
  induction a with
  | nil => simpa using b
  | cons h _ ih =>
    simpa only [Nat.add_succ, Path.Homotopic.Quotient.trans_assoc,add_assoc] using
      Word.cons h (ih b)

def Budget (D : Edges (@id Z)) {x y : Z} (f : Path.Homotopic.Quotient x y) (r : ℝ) : Prop :=
  ∃ n d, d ≤ r ∧ Word D n x y f d

variable {D : Edges (@id Z)} {x y z : Z} {f : Path.Homotopic.Quotient x y}
  {g : Path.Homotopic.Quotient y z} {r s : ℝ}

theorem Budget.zero (D : Edges (@id Z)) (x : Z) :
    Budget D (Path.Homotopic.Quotient.refl x) 0 := ⟨0,0,le_rfl,.nil _⟩

theorem Budget.trans (a : Budget D f r) (b : Budget D g s) : Budget D (f.trans g) (r+s) := by
  obtain ⟨_,_,ha,wa⟩ := a
  obtain ⟨_,_,hb,wb⟩ := b
  exact ⟨_,_,add_le_add ha hb,wa.append wb⟩

theorem Budget.mono (a : Budget D f r) (h : r ≤ s) : Budget D f s := by
  obtain ⟨_,_,ha,wa⟩ := a
  exact ⟨_,_,ha.trans h,wa⟩

theorem Budget.cast {x' y' : Z} (a : Budget D f r) (hx : x' = x) (hy : y' = y) :
    Budget D (f.cast hx hy) r := by
  subst x' y'
  simpa using a

def affine (x y : ℍ) : Path x y :=
  ⟨⟨segment x y,segment_continuous continuous_const continuous_const continuous_id⟩,
    segment_zero _ _,segment_one _ _⟩

def reference (F : C(ℍ,Z)) (x y : ℍ) : Path.Homotopic.Quotient (F x) (F y) :=
  mapped F (affine x y) rfl rfl

theorem reference_change (F : C(ℍ,Z)) {x y : ℍ} (c : Path x y) :
    mapped F c rfl rfl = reference F x y :=
  Path.Homotopic.Quotient.eq.mpr ((SimplyConnectedSpace.paths_homotopic c (affine x y)).map F)

theorem reference_trans (F : C(ℍ,Z)) (x y z : ℍ) :
    (reference F x y).trans (reference F y z) = reference F x z := by
  unfold reference
  rw [← mapped_trans]
  exact reference_change _ _

theorem reference_refl (F : C(ℍ,Z)) (x : ℍ) :
    reference F x x = Path.Homotopic.Quotient.refl (F x) :=
  mapped_null F _ rfl (SimplyConnectedSpace.paths_homotopic ..)

def LocalBudget (D : Edges (@id Z)) (F : C(ℍ,Z)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ z : ℍ, ∃ U : Set ℍ, IsOpen U ∧ z ∈ U ∧
    ∀ x ∈ U, ∀ y ∈ U, Budget D (reference F x y) ((1+ε)*dist x y)

theorem segment_budget {F : C(ℍ,Z)} (h : LocalBudget D F) {ε : ℝ} (he : 0 < ε)
    {x y : ℍ} (p : Path x y)
    (hp : ∀ s t : I, dist (p s) (p t) = |(s : ℝ) - (t : ℝ)| * dist x y) :
    Budget D (reference F x y) ((1+ε)*dist x y) := by
  choose U ho hu hb using h ε he
  obtain ⟨t,ht,hm,⟨n,hn⟩,hs⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun z => p ⁻¹' U z) (fun z => (ho z).preimage p.continuous)
      (fun s _ => mem_iUnion.mpr ⟨p s,hu _⟩)
  have go (k : ℕ) : Budget D (reference F x (p (t k))) ((1+ε)*((t k : ℝ)*dist x y)) := by
    induction k with
    | zero =>
      rw [ht,p.source,reference_refl,Set.Icc.coe_zero,zero_mul,mul_zero]
      exact Budget.zero D _
    | succ k ih =>
      obtain ⟨z,hz⟩ := hs k
      have hle : t k ≤ t (k+1) := hm (Nat.le_succ k)
      have step := hb z _ (hz (left_mem_Icc.mpr hle)) _ (hz (right_mem_Icc.mpr hle))
      have join := ih.trans step
      rw [reference_trans,hp,abs_of_nonpos (sub_nonpos.mpr (show (t k : ℝ) ≤ (t (k+1) : ℝ)
        from hle))] at join
      exact join.mono (by apply le_of_eq; ring)
  have hh := go n
  rw [hn n le_rfl,p.target,Set.Icc.coe_one,one_mul] at hh
  exact hh

end EveryGenus37.Slit

