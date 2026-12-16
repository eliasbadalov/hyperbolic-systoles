import EveryGenus37.Seed
import EveryGenus37.Tower

open NumberField Module Finset Density Density.Primes
open scoped NumberField Classical
namespace EveryGenus37
set_option exponentiation.threshold 50000
set_option maxRecDepth 5000

theorem first_segment {R S : Finset ℕ} {k b : ℕ} (h : S.card = k) (hs : R ⊆ S)
    (hb : ∀ p ∈ R, p < b) (i : Fin k) (hi : i.val < R.card) :
    S.orderEmbOfFin h i < b := by
  by_contra! hge
  let e := S.orderIsoOfFin h
  let f : R → S := fun p => ⟨p, hs p.2⟩
  have hf (p : R) : e.symm (f p) < i := by
    rw [← e.lt_iff_lt, e.apply_symm_apply]
    exact (hb p p.2).trans_le hge
  let j : R → Fin i.val := fun p => ⟨(e.symm (f p)).val,hf p⟩
  have hj : Function.Injective j := by
    intro x y hxy
    have h' : e.symm (f x) = e.symm (f y) := Fin.ext (congrArg (fun z : Fin i.val => z.val) hxy)
    exact Subtype.ext (congrArg (fun z : S => z.val) (e.symm.injective h'))
  have := Fintype.card_le_of_injective j hj
  rw [Fintype.card_fin, Fintype.card_coe] at this
  omega

/-- All marks include the two reserves. Bounds on smaller ranks
hold simultaneously for the same ordering. -/
def MarkBounds (p : Fin 2097154 ↪o ℕ) : Prop :=
    (∀ i, (p i).Prime ∧ 2^16 < p i ∧ p i < 2^27) ∧
    (∀ i, i.val < 600000 → p i < 2^25) ∧ (∀ i, i.val < 1100000 → p i < 2^26)

theorem select_marks {P u : ℕ}
    (h₁ : 600000 ≤ (passing (pool 25) P u).card)
    (h₂ : 1100000 ≤ (passing (pool 26) P u).card)
    (h₃ : 2097154 ≤ (passing (pool 27) P u).card) :
    ∃ (S : Finset ℕ) (h : S.card = 2097154), MarkBounds (S.orderEmbOfFin h) ∧
      S ⊆ passing (pool 27) P u := by
  have mono {b c : ℕ} (h : b ≤ c) : passing (pool b) P u ⊆ passing (pool c) P u :=
    fun _ hp => mem_filter.mpr ⟨interval_mono (Nat.pow_le_pow_right (by decide) h)
      (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  obtain ⟨R,hR,hr⟩ := exists_subset_card_eq h₁
  obtain ⟨T,hrt,hT,ht⟩ := exists_subsuperset_card_eq
    (hR.trans (mono (by decide : 25 ≤ 26))) (by omega : R.card ≤ 1100000) h₂
  obtain ⟨S,hts,hS,hs⟩ := exists_subsuperset_card_eq
    (hT.trans (mono (by decide : 26 ≤ 27))) (by omega : T.card ≤ 2097154) h₃
  refine ⟨S,hs,⟨fun i => interval_mem (by decide : 2 ≤ 27)
    (mem_filter.mp (hS (S.orderEmbOfFin_mem hs i))).1,?_,?_⟩,hS⟩
  · exact fun i hi => first_segment hs (hrt.trans hts)
      (fun _ hp => (interval_mem (by decide : 2 ≤ 25) (mem_filter.mp (hR hp)).1).2.2)
      i (by omega)
  · exact fun i hi => first_segment hs hts
      (fun _ hp => (interval_mem (by decide : 2 ≤ 26) (mem_filter.mp (hT hp)).1).2.2)
      i (by omega)

theorem seed_field_at {s : ℕ} (l : 2160 ≤ s) (u' : s ≤ 2941) :
    ∃ (k : Type) (_ : Field k) (_ : NumberField k) (S T : Finset ℕ) (hs : S.card = 2097154),
      MarkBounds (S.orderEmbOfFin hs) ∧ IsTotallyReal k ∧ finrank ℚ k = 2 ∧
      (discr k).natAbs ≤ 2^((8*s-1304)*2) ∧ Disjoint S T ∧
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime) ∧
      (∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ∣ (discr k).natAbs) ∧ s ≤ T.card := by
  obtain ⟨R,hr,hR,hprod⟩ := choose_seed_at (m := s+80) (by omega) (by omega)
  obtain ⟨u,hu,hU,h₁,h₂,h₃⟩ := simultaneous_seed hR
  obtain ⟨S,hs,hm,hS⟩ := select_marks h₁ h₂ h₃
  have ps (p) (hp : p ∈ R) := interval_mem (by decide : 2 ≤ 16) (hR hp)
  have pr (p) (hp : p ∈ R) := (ps p hp).1
  have hP : 0 < auxiliaryProduct R := prod_pos (fun p hp => (pr p hp).pos)
  obtain ⟨a,e,ha,he,heq,hsq⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos hP hu)
  let T := R.filter (fun q => ¬ q ∣ u)
  have hct : s ≤ T.card := by
    have := few_lost pr hu hU
    have := card_filter_add_card_filter_not (s := R) (fun q => q ∣ u)
    unfold T
    omega
  have hT (q) (hq : q ∈ T) : q.Prime ∧ 2 < q ∧ q < 2^16 ∧ q ∣ a := by
    obtain ⟨h,h'⟩ := mem_filter.mp hq
    exact ⟨pr q h,(ps q h).2.1,(ps q h).2.2,retained pr h h' heq⟩
  have hns : ¬IsSquare a := by
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨hpr,-,-,hd⟩ := hT q hq
    rintro ⟨z,rfl⟩
    have hdz : q ∣ z := (hpr.dvd_mul.mp hd).elim id id
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq q hpr) (mul_dvd_mul hdz hdz)
  obtain ⟨k,kf,kn,hreal,hk,x,hx,ht⟩ := quadratic_base hns
  obtain ⟨i,hi⟩ := quadratic_index hk x hx ht
  have prodCap := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hprod hU.le)
  refine ⟨k,kf,kn,S,T,hs,hm,hreal,hk,?_,?_,?_,?_,hct⟩
  · have hd : (discr k).natAbs ∣ 4*a := by rw [hi]; exact dvd_mul_left _ _
    have hda := Nat.le_of_dvd (by positivity : 0 < 4*a) hd
    have hae := Nat.le_mul_of_pos_left a (by positivity : 0 < e^2)
    rw [heq] at hae
    refine hda.trans ((Nat.mul_le_mul_left 4 hae).trans (prodCap.trans ?_))
    rw [show (4:ℕ) = 2^2 by decide,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply disjoint_left.mpr
    intro q hq hq'
    exact lt_asymm (hT q hq').2.2.1
      (interval_mem (by decide : 2 ≤ 27) (mem_filter.mp (hS hq)).1).2.1
  · intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp (hS hp)
    obtain ⟨pp,hl,-⟩ := interval_mem (by decide : 2 ≤ 27) h
    refine ⟨pp,by omega,inert_of_nonsquare hk x hx pp (fun hsq' => h' ?_)⟩
    rw [← Nat.cast_mul,← heq,Nat.cast_mul,Nat.cast_pow]
    exact (IsSquare.sq _).mul hsq'
  · intro q hq
    obtain ⟨pp,hl,-,hd⟩ := hT q hq
    exact ⟨pp,hl,odd_discr_divisor hi hsq pp hl hd⟩

theorem seed_field :
    ∃ (k : Type) (_ : Field k) (_ : NumberField k) (S T : Finset ℕ) (hs : S.card = 2097154),
      MarkBounds (S.orderEmbOfFin hs) ∧ IsTotallyReal k ∧ finrank ℚ k = 2 ∧
      (discr k).natAbs ≤ 2^(22366*2) ∧ Disjoint S T ∧
      (∀ p ∈ S, p.Prime ∧ 2 < p ∧ (primeIdealOf k p).IsPrime) ∧
      (∀ q ∈ T, q.Prime ∧ 2 < q ∧ q ∣ (discr k).natAbs) ∧ 2920 ≤ T.card := by
  obtain ⟨k,kf,kn,S,T,hs,hm,hreal,hk,hδ,hdis,hp,hq,ht⟩ :=
    seed_field_at (s := 2920) (by decide) (by decide)
  exact ⟨k,kf,kn,S,T,hs,hm,hreal,hk,hδ.trans
    (Nat.pow_le_pow_right (by decide) (by decide)),hdis,hp,hq,ht⟩

theorem marked_tower :
    ∃ (k : Type) (_ : Field k) (_ : NumberField k) (p : Fin 2097154 ↪o ℕ),
      MarkBounds p ∧ IsTotallyReal k ∧ finrank ℚ k = 2 ∧
      (discr k).natAbs ≤ 2^(22366*2) ∧ (∀ i, (primeIdealOf k (p i)).IsPrime) ∧
      ∀ j : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra k K)
        (F : IntermediateField k K),
        IsTotallyReal K ∧ IsTotallyReal F ∧ IsGalois k K ∧ IsGalois k F ∧
        finrank ℚ K = 2^(j+241) ∧ finrank ℚ F = 2^(j+1) ∧ finrank F K = 2^240 ∧
        differentIdeal (𝓞 k) (𝓞 K) = ⊤ ∧ (discr K).natAbs ≤ 2^(22366 * finrank ℚ K) ∧
        (∀ i, MarkedSplit k K (p i) ∧ MarkedSplit k F (p i)) := by
  obtain ⟨k,kf,kn,S,T,hs,hm,hreal,hk,hδ,hdis,hp,hq,ht⟩ := seed_field
  refine ⟨k,kf,kn,S.orderEmbOfFin hs,hm,hreal,hk,hδ,
    fun i => (hp _ (S.orderEmbOfFin_mem hs i)).2.2,fun j => ?_⟩
  obtain ⟨K,Kf,Kn,Ka,F,hr,hfr,hg,hfg,hn,hf,hrk,hD,hb,hsp⟩ :=
    split_stages k hk hδ S T hdis hp hq hs.le ht j
  exact ⟨K,Kf,Kn,Ka,F,hr,hfr,hg,hfg,hn,hf,hrk,hD,hb,
    fun i => hsp _ (S.orderEmbOfFin_mem hs i)⟩

end EveryGenus37
