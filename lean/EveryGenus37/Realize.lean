import EveryGenus37.ExplicitBase
import EveryGenus37.OrderBridge
import EveryGenus37.Profile

open NumberField Module Real Density Density.Quat Filter Finset
open scoped NumberField MatrixGroups UpperHalfPlane
noncomputable section
namespace EveryGenus37
open Bounds Trace

variable {K : Type} [Field K] [IsTotallyReal K] {σ₀ : K →+* ℂ} {b : 𝓞 K}

/-- One concrete congruence subgroup, specified by a finite list of
ideals and a common system of sign labels. No surface, index formula
or prescribed genus enters this predicate. -/
def LocalGap (s : Signature σ₀ (-1) b) (J c : ℕ) (L : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (I : ι → Ideal (𝓞 K)) (label : ι → Option (Fin J)),
    (∀ i, Finite (localOnes I b i)) ∧ (∀ j, ∃ i, label i = some j ∧ (2 : 𝓞 K) ∉ I i) ∧
    (∏ i, Nat.card (localOnes I b i)) = c ∧
    ∀ γ : (orderLevel I b label).map s.action, γ ≠ 1 →
      2 * Real.exp (L/2) < |Density.realTrace γ|

theorem local_cover {B c J : ℕ} {L : ℝ} (hB : 0 < B) (hL : 0 < L)
    (X : Surface (B+1)) (s : Signature σ₀ (-1) b) (f : X.Γ →* Ones (-1) b)
    (hact : ∀ γ, s.action (f γ) = γ.val) (h : LocalGap s J c L) :
    ∃ d : ℕ, 0 < d ∧ 2^J * d = c ∧ ∃ Y : Surface (d*B+1), L ≤ sys Y := by
  obtain ⟨ι,fi,I,label,hfin,hl,hc,gap⟩ := h
  have hgap (x : X.Γ) (hx : f x ∈ orderLevel I b label) (hne : x ≠ 1) (z : ℍ) :
      L ≤ dist z (x • z) := by
    let y : (orderLevel I b label).map s.action := ⟨x.val,f x,hx,hact x⟩
    have hy : y ≠ 1 := fun h => hne (Subtype.ext (congrArg (fun a : (orderLevel I b label).map s.action => a.val) h))
    exact (Density.displacement_of_trace y z L (gap y hy)).le
  obtain ⟨d,hd,he,hY⟩ := order_donor hB hL X b f I label hl hgap
  rw [Fintype.card_fin,hc] at he
  exact ⟨d,hd,he,hY⟩

/-- The local product is C times the full rows. For deletion i it is
C times the other rows times the residual M part of row i. -/
def Profiles {k : ℕ} (s : Signature σ₀ (-1) b) (g n : ℕ) (p e : Fin k → ℕ) : Prop :=
  let t := level n g
  let J := pairs n t
  ∃ (N C : ℕ) (row bare U : Fin k → ℕ),
    0 < N ∧ bits n N ≤ t+201 ∧ C * (∏ i, row i) ≤ 2^(125*n)*N^3 ∧
    (∀ i, row i = bare i * U i) ∧ (∀ i, p i ^ (n * (3 * e i - 2)) ∣ U i) ∧
    LocalGap s J (C * ∏ i, row i) (lengthGoal g) ∧
    ∀ i, LocalGap s J (C * ((∏ j ∈ univ.erase i, row j) * bare i)) (lengthGoal g)

theorem realize_profiles {n g B : ℕ} (sew : SlitSewing) (place : PlacementAt g)
    (hg : 2 ≤ g) (hn : 0 < n) (l : 28300000 ≤ level n g) (u : level n g ≤ 56600000)
    {p e : Fin (count (level n g)) → ℕ} (hp : ∀ i, (p i).Prime) (inj : Function.Injective p)
    (he : ∀ i, 1 ≤ e i) (base : nuOne p ≤ 27*count (level n g) - 1700000)
    (depth : level n g + 200 - nu p e < (seedBits (level n g) : ℝ) + 47)
    (hB : 0 < B) (cap : B ≤ 2^((orderBits (seedBits (level n g)) + 20)*n))
    (X : Surface (B+1)) (s : Signature σ₀ (-1) b) (f : X.Γ →* Ones (-1) b)
    (hact : ∀ γ, s.action (f γ) = γ.val) (h : Profiles s g n p e) :
    ∃ Y : Surface g, lengthGoal g ≤ sys Y := by
  obtain ⟨N,C,row,bare,U,hN,hv,hcard,hrow,hdiv,anchor,del⟩ := h
  obtain ⟨d,hd,ha,hX⟩ := local_cover hB (length_pos hg) X s f hact anchor
  choose D hD hd' hY using fun i => local_cover hB (length_pos hg) X s f hact (del i)
  have fac := profile_ratio ha hd' hrow B
  have high := profile_bound hn hB hd hN cap (ha.le.trans hcard) hv
  exact assemble_order sew hg place hn rfl l u (B := fun i => D i*B) hp inj he base depth
    (Nat.mul_pos hd hB) fac hdiv high ⟨_,dvd_refl _,hX⟩ (fun i => ⟨_,dvd_refl _,hY i⟩)

end EveryGenus37
