import Density.RadicalStep
import Density.ClassBound

open NumberField Module
open scoped NumberField
namespace Density.Tower

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

/-- A terminal stage admits no nontrivial squareclass satisfying all
of the real, ideal and residue conditions. -/
def ClosedRoots (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    (S : Finset ℕ) : Prop :=
  ∀ a : 𝓞 L, Stable k (a:L) → AllPositive (a:L) → IsSquare (Ideal.span {a}) →
    GoodTwo a → GoodOdd k S a → IsSquare (a:L)

theorem closed_roots [IsTotallyReal L] [IsGalois k L]
    {S : Finset ℕ} {e : ℕ} (he : finrank k L = 2^e) (hu : differentIdeal (𝓞 k) (𝓞 L) = ⊤)
    (hsp : ∀ p ∈ S, MarkedSplit k L p) (hd : Dyadic k L)
    (hmax : ∀ e', Small k S e' → e' ≤ e) : ClosedRoots k L S := by
  intro a hf hp hJ h₂ ho
  by_contra ha
  exact Nat.not_succ_le_self _ (hmax _ (radical_step he hu hsp hd ha hf hp hJ h₂ ho))

omit [NumberField L] in
theorem away_nat {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 L)) [P.IsMaximal] (hm : (p:𝓞 L) ∈ P)
    {a : ℕ} (ha : ¬p ∣ a) : (a:𝓞 L) ∉ P := by
  let F := 𝓞 L ⧸ P
  let : Field F := Ideal.Quotient.field P
  let : CharP F p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← map_natCast (Ideal.Quotient.mk P),Ideal.Quotient.eq_zero_iff_mem]
    exact hm
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast]
  exact mt (CharP.cast_eq_zero_iff F p a).mp ha

theorem eight_of_closed (hk : finrank ℚ k = 2)
    {S T : Finset ℕ} (hd : Disjoint S T) (hs : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (ht : ∀ q ∈ T, q ∣ (discr k).natAbs) (hsp : ∀ p ∈ S, MarkedSplit k L p)
    (hc : ClosedRoots k L S) : RootsEight L T := by
  intro a ha h
  have hz : ((a:𝓞 L):L) = (a:L) := map_natCast (algebraMap (𝓞 L) L) a
  rw [← hz]
  apply hc
  · intro g
    exact ⟨1,by rw [hz,map_natCast]; simp⟩
  · intro φ
    refine ⟨Real.sqrt a,?_⟩
    rw [hz,map_natCast,← Complex.ofReal_pow, Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  · obtain ⟨I,hi⟩ := support_square k hk a (fun p hp hh => ht p (h p hp hh))
    refine ⟨I.map (algebraMap (𝓞 k) (𝓞 L)),?_⟩
    rw [← pow_two,← Ideal.map_pow,hi,primeIdealOf,Ideal.map_span,Set.image_singleton,map_natCast]
  · intro P hP hm
    have hm' : ((2:ℕ):𝓞 L) ∈ P := by simpa using hm
    refine ⟨away_nat Nat.prime_two P hm' (by omega),1,1,?_,?_⟩
    · exact fun hu => Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one P).mpr hu)
    · refine ⟨(↑(a/8):𝓞 L),?_⟩
      have he : (a:𝓞 L) = 8*(↑(a/8):𝓞 L)+1 := by exact_mod_cast (show a = 8*(a/8)+1 by omega)
      rw [he]
      ring
  intro p hps P hP hpl
  have hm : (p:𝓞 L) ∈ P := by
    rw [← map_natCast (algebraMap (𝓞 k) (𝓞 L)),← Ideal.mem_of_liesOver P (primeIdealOf k p)]
    exact Ideal.mem_span_singleton_self _
  have hn : P.absNorm = p^2 := by
    rw [← Ideal.absNorm_pow_inertiaDeg (primeIdealOf k p) P,(hsp p hps P hP hpl).2,pow_one,
      primeIdealOf,Ideal.absNorm_span_natCast,RingOfIntegers.rank,hk]
  obtain ⟨hpr,ho⟩ := hs p hps
  have hpa : ¬ p ∣ a := fun hh => Finset.disjoint_left.mp hd hps (h p hpr hh)
  obtain ⟨x,hx⟩ := residue_representative P hpr ho hm hn a hpa
  refine ⟨?_,away_nat hpr P hm hpa,x,?_⟩
  · simpa using away_nat hpr P hm (Nat.not_dvd_of_pos_of_lt (by decide) ho)
  · simpa using P.neg_mem hx

end Density.Tower
