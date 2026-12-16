import Density.Depth
import Density.FieldSupply
import Density.TraceLink

open NumberField Finset Module
open scoped NumberField MatrixGroups
namespace Density

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]
  {a : ℕ} (s : Primes.Lists a) (H : ℕ → Subgroup (E ≃ₐ[k] E))

structure Covers (v : Layout k E s.level) : Prop where
  count : v.S.card = U
  step : ∀ j < r, ∀ p ∈ s.primes j, ∃ i : v.S, i.val = p ∧
    v.child i = H j ∧ v.parent i = H (j+1)

private theorem select_step (n : ℕ) (hn : n ≤ r) :
    ∃ f : ((range n).biUnion s.primes) → ℕ, (∀ p, f p < r) ∧
    ∀ j < n, ∀ p ∈ s.primes j, ∃ i : (range n).biUnion s.primes,
      i.val = p ∧ f i = j := by
  have h (p : (range n).biUnion s.primes) : ∃ j, j < n ∧ p.val ∈ s.primes j := by
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp p.prop
    exact ⟨j,mem_range.mp hj,hp⟩
  choose f hf ht using h
  refine ⟨f,fun p => (hf p).trans_le hn,?_⟩
  intro j hj p hp
  let i : (range n).biUnion s.primes := ⟨p,mem_biUnion.mpr ⟨j,mem_range.mpr hj,hp⟩⟩
  refine ⟨i,rfl,?_⟩
  by_contra hne
  exact disjoint_left.mp (s.disjoint _ ((hf i).trans_le hn) j (hj.trans_le hn) hne) (ht i) hp

theorem layout_for_stage [IsGalois k E] {T : Finset ℕ}
    (hk : SuitableBase a s k T) (hs : ∀ p ∈ s.all, MarkedSplit k E p)
    (hc : ∀ j ≤ r, Nat.card (H j) = 2^j) (hm : ∀ j < r, H j ≤ H (j+1)) :
    ∃ v : Layout k E s.level, Covers s H v := by
  obtain ⟨_,hdeg,_,_,hb,_⟩ := hk
  have hsel : ∃ f : s.all → ℕ, (∀ p, f p < r) ∧
      ∀ j < r, ∀ p ∈ s.primes j, ∃ i : s.all, i.val = p ∧ f i = j :=
    select_step s r le_rfl
  have hd0 := s.level_all
  have hn := s.count
  generalize s.all = S at hsel hd0 hn hb hs
  obtain ⟨f,hf,ht⟩ := hsel
  have hex (p : S) : Nonempty (LocalPlan p.val (s.level/p.val) (H (f p)) (H (f p + 1))) := by
    obtain ⟨hp,ho,hi⟩ := hb p.val p.prop
    obtain ⟨o⟩ := split_orbit hp hdeg hi (hs p.val p.prop)
    have hcard : Nat.card (H (f p + 1)) = 2 * Nat.card (H (f p)) := by
      rw [hc _ (Nat.succ_le_of_lt (hf p)), hc _ (hf p).le, pow_succ, mul_comm]
    obtain ⟨v⟩ := rows_exist (hm _ (hf p)) hcard
    apply plan_exists o v hp ho
    have hd := exclude_prime (S := S) (fun q hq => (hb q hq).1) p.prop
    rw [← hd0] at hd
    exact hd
  let v : Layout k E s.level := ⟨S,hd0,fun p => (hb _ p.prop).1,
    fun p => (hb _ p.prop).2.1,fun p => H (f p),fun p => H (f p+1),fun p => (hex p).some⟩
  refine ⟨v,hn,?_⟩
  intro j hj p hp
  obtain ⟨i,hi,he⟩ := ht j hj p hp
  exact ⟨i,hi,congrArg H he,congrArg (fun l => H (l+1)) he⟩

variable {s H}

theorem Covers.pairing {v : Layout k E s.level} (hv : Covers s H v) {m x : 𝓞 E}
    {R : Type} [CommRing R] {e : R ≃+* (𝓞 E ⧸ levelIdeal s.level m)} {M : SL(2,R)}
    (h : v.Fits m) (u : Layout.Lift e M x) (hs : M ∈ Layout.signs e h) :
    ∃ w : 𝓞 E, x-2 = m^2*w ∧ ∀ j < r, ∀ p ∈ s.primes j, ∃ c : ReductionAt k E p,
      Nonempty (Pairing c (H j) (H (j+1)) w (s.level / p)) := by
  obtain ⟨w,hw,hu⟩ := Layout.signed_pairing h u hs
  refine ⟨w,hw,?_⟩
  intro j hj p hp
  obtain ⟨i,rfl,hc,hk⟩ := hv.step j hj p hp
  rw [← hc, ← hk]
  exact ⟨_,hu i⟩

end Density
