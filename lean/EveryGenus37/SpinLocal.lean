import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.SqrtDeriv

/-! A square root of a nonvanishing section of the square of a line
bundle on a simply connected base. The two choices form a covering.
All equalities are imposed on the actual overlaps. -/

open Set Filter Topology
noncomputable section
namespace EveryGenus37.Spin

theorem square_sqrt (z : ℂ) : z.sqrt ^ 2 = z := by
  by_cases h : z = 0
  · simp [h]
  rw [sqrt_eq_exp h,sq,← Complex.exp_add,add_halves,Complex.exp_log h]

abbrev Signs := {z : ℂ // z ^ 2 = 1}

theorem signs_finite : Finite Signs := by
  have h : {z : ℂ | z ^ 2 = 1} ⊆ ({1,-1} : Set ℂ) := by
    intro z hz
    exact sq_eq_one_iff.mp hz
  exact (((Set.finite_singleton (-1:ℂ)).insert 1).subset h).to_subtype

variable {B ι : Type} [TopologicalSpace B]

structure Squares (B ι : Type) [TopologicalSpace B] where
  U : ι → Set B
  op : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  d : ι → B → ℂ
  nz : ∀ i x, x ∈ U i → d i x ≠ 0
  cont : ∀ i, ContinuousOn (d i) (U i)
  c : ι → ι → B → ℂ
  change : ∀ i j, ContinuousOn (c i j) (U i ∩ U j)
  square : ∀ i j x, x ∈ U i → x ∈ U j → c i j x ^ 2 * d i x = d j x
  cocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
    c j k x * c i j x = c i k x

namespace Squares
variable (A : Squares B ι)

theorem cnz {i j x} (hi : x ∈ A.U i) (hj : x ∈ A.U j) : A.c i j x ≠ 0 := by
  intro he
  apply A.nz j x hj
  rw [← A.square i j x hi hj,he]
  simp

theorem self {i x} (hi : x ∈ A.U i) : A.c i i x = 1 :=
  mul_right_cancel₀ (A.cnz hi hi) ((A.cocycle i i i x hi hi hi).trans (one_mul _).symm)

def idx (x : B) := (A.cover x).choose

theorem mem (x : B) : x ∈ A.U (A.idx x) := (A.cover x).choose_spec

def V (x : B) := A.U (A.idx x) ∩ {y | 0 < (A.d (A.idx x) y / A.d (A.idx x) x).re}

theorem opV (x : B) : IsOpen (A.V x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have h := (A.op _).mem_nhds hy.1
  have hq : ContinuousAt (fun z => (A.d (A.idx x) z / A.d (A.idx x) x).re) y :=
    Complex.continuous_re.continuousAt.comp (((A.cont _).continuousAt h).div_const (A.d (A.idx x) x))
  exact inter_mem h (hq (Ioi_mem_nhds hy.2))

theorem memV (x : B) : x ∈ A.V x :=
  ⟨A.mem x,by simp [A.nz _ _ (A.mem x)]⟩

def r (x y : B) :=
  (A.d (A.idx x) y / A.d (A.idx x) x).sqrt * (A.d (A.idx x) x).sqrt

theorem rsq (x y : B) : A.r x y ^ 2 = A.d (A.idx x) y := by
  rw [r,mul_pow,square_sqrt,square_sqrt,div_mul_cancel₀ _ (A.nz _ _ (A.mem x))]

theorem rnz {x y : B} (h : y ∈ A.V x) : A.r x y ≠ 0 := by
  intro he
  apply A.nz _ _ h.1
  rw [← A.rsq x y,he]
  simp

theorem rc (x : B) : ContinuousOn (A.r x) (A.V x) := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  have h := ((A.cont _).continuousAt ((A.op _).mem_nhds hy.1)).div_const (A.d (A.idx x) x)
  have hc : ContinuousAt (fun z => (A.d (A.idx x) z / A.d (A.idx x) x).sqrt) y :=
    (Complex.continuousAt_sqrt (Or.inl (le_of_lt hy.2))).comp
      (f := fun z => A.d (A.idx x) z / A.d (A.idx x) x) h
  exact hc.mul continuousAt_const

def mult (x y t : B) : ℂ := A.c (A.idx x) (A.idx y) t * A.r x t / A.r y t

theorem mult_sq {x y t : B} (h : t ∈ A.V x ∩ A.V y) : A.mult x y t ^ 2 = 1 := by
  rw [mult,div_pow,mul_pow,A.rsq,A.rsq,A.square _ _ _ h.1.1 h.2.1,div_self (A.nz _ _ h.2.1)]

theorem mult_cont (x y : B) : ContinuousOn (A.mult x y) (A.V x ∩ A.V y) :=
  (((A.change _ _).mono (fun _ h => ⟨h.1.1,h.2.1⟩)).mul
    ((A.rc x).mono inter_subset_left)).div ((A.rc y).mono inter_subset_right)
      (fun _ h => A.rnz h.2)

open scoped Classical in
def sign (x y t : B) (a : Signs) : Signs :=
  if h : t ∈ A.V x ∩ A.V y then
    ⟨A.mult x y t * a.val, by rw [mul_pow,A.mult_sq h,a.property,mul_one]⟩
  else a

theorem val_sign {x y t : B} (h : t ∈ A.V x ∩ A.V y) (a : Signs) :
    (A.sign x y t a).val = A.mult x y t * a.val := by
  simp only [sign,dite_eq_left h]

def core : FiberBundleCore B B Signs where
  baseSet := A.V
  isOpen_baseSet := A.opV
  indexAt := id
  mem_baseSet_at := A.memV
  coordChange := A.sign
  coordChange_self := by
    intro i t ht a
    apply Subtype.ext
    rw [A.val_sign ⟨ht,ht⟩,mult,A.self ht.1,one_mul,div_self (A.rnz ht),one_mul]
  continuousOn_coordChange := by
    intro x y
    apply IsEmbedding.subtypeVal.continuousOn_iff.mpr
    have hm : ContinuousOn (fun p : B × Signs => A.mult x y p.1 * p.2.val)
        ((A.V x ∩ A.V y) ×ˢ univ) :=
      ((A.mult_cont x y).comp continuous_fst.continuousOn
        (fun _ hp => hp.1)).mul (continuous_subtype_val.comp continuous_snd).continuousOn
    exact hm.congr fun p hp => A.val_sign hp.1 p.2
  coordChange_comp := by
    intro i j k t ht a
    obtain ⟨⟨hi,hj⟩,hk⟩ := ht
    apply Subtype.ext
    rw [A.val_sign ⟨hj,hk⟩, A.val_sign ⟨hi,hj⟩, A.val_sign ⟨hi,hk⟩]
    unfold mult
    rw [← A.cocycle _ _ _ t hi.1 hj.1 hk.1]
    have h := A.rnz hj
    have h' := A.rnz hk
    field_simp

end Squares
end EveryGenus37.Spin
