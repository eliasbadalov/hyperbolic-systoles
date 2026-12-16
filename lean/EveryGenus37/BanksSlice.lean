import EveryGenus37.BanksDonor
import EveryGenus37.BanksOverlap
import EveryGenus37.ConformalRaw

/-! The raw area is the sum of the two donor areas. An injective
sector maps into a single small lift of a donor. Along a seam, the
real diameter is null and the two strict half disks suffice. -/

open Set MeasureTheory Density Metric Filter
open scoped UpperHalfPlane ENNReal Classical Pointwise
noncomputable section
namespace EveryGenus37.Banks.Patch
open Slit Conformal

variable {p q : ℕ} {ι Z : Type} [TopologicalSpace Z] {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L : ℝ} {hL : 0 < L}
    {ha : DisjointCuts (translates X a) L} {hb : DisjointCuts (translates Y b) L}
    {P : Patch Z} {w : Frames} {s u : Set ℂ}

theorem point_inj (hw : P.Small L w) (hu : u ⊆ P.e.target)
    (hsign : P.m = 2 → ∀ z ∈ u, -z ∉ u) : InjOn (P.point w) u := by
  intro z hz y hy he
  have h : z ^ P.m = y ^ P.m := diskPoint_inj w P.t P.d
    (by simpa only [mem_ball,dist_zero_right] using (hw z (P.mem.mp (hu hz)).le).1)
    (by simpa only [mem_ball,dist_zero_right] using (hw y (P.mem.mp (hu hy)).le).1) he
  rcases P.order with h1|h2
  · simpa only [h1,pow_one] using h
  · rw [h2] at h
    exact (eq_or_eq_neg_of_sq_eq_sq z y h).resolve_right
      (fun e => hsign h2 y hy (e ▸ hz))

theorem donor_slice [Finite ι] [MeasurableSpace Z] [BorelSpace Z]
    (hL : 0 < L) (hx : L ≤ sys X) (sa : Spaced (translates X a) L)
    (proj : C(Sheet X a L,Z)) {D : Set ℍ} (hD : IsFundamentalDomain X.Γ D volume)
    (he : ∀ x y, proj x = proj y ↔ ∃ γ : X.Γ, deck X a L γ y = x)
    (hs : MeasurableSet s) (ht : s ⊆ P.e.target)
    (hu : MeasurableSet u) (hus : u ⊆ s) (hw : P.Small L w)
    (hsign : P.m = 2 → ∀ z ∈ u, -z ∉ u)
    (hm : ∀ z ∈ u, P.Models proj w z)
    (hf : ∀ z ∈ s, ∀ x : Sheet X a L, x.val.1 ∉ cuts (translates X a) L →
      proj x = P.e.symm z → z ∈ u) :
    donor proj D (P.e.symm '' s) =
      ∫⁻ z : ℂ in u, ENNReal.ofReal (density P.m z ^ 2) := by
  have hut := hus.trans ht
  obtain ⟨hT,hv⟩ := diskPoint_volume w P.t P.d P.order hu
    (fun _ hz => unit (P := P) (hut hz)) (point_inj hw hut hsign)
  refine (donor_apply hL hx sa proj hD (measurable_chart_image _ hs ht) hT ?_ ?_).trans hv
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨v,hv',rfl⟩
    exact (small_pair hw (hut hz) (hut hv')).trans (by linarith)
  intro x hxo
  constructor
  · rintro ⟨z,hz,hez⟩
    have hz' := hf z hz (canonicalLift _ _ x) hxo hez.symm
    obtain ⟨y,hy,hy'⟩ := hm z hz'
    obtain ⟨γ,hγ⟩ := (he (canonicalLift _ _ x) y).mp (hez.symm.trans hy.symm)
    refine ⟨γ,P.point w z,⟨z,hz',rfl⟩,?_⟩
    rw [← hy']
    exact congrArg (fun y : Sheet X a L => y.val.1) hγ
  · rintro ⟨γ,_,⟨z,hz,rfl⟩,rfl⟩
    obtain ⟨y,hy,hy'⟩ := hm z hz
    have hγ : (deck X a L γ y).val.1 = γ • P.point w z := by rw [deck_fst,hy']
    have he' := canonical_lift_of_away hL (deck X a L γ y)
      (by rw [hγ]; exact hxo)
    rw [hγ] at he'
    exact ⟨z,hus hz,hy.symm.trans ((he _ _).mpr ⟨γ,he'.symm⟩).symm⟩

theorem halves_integral (m : ℕ) (hs : MeasurableSet s) :
    (∫⁻ z : ℂ in s ∩ {z : ℂ | 0 < z.im}, ENNReal.ofReal (density m z ^ 2)) +
    (∫⁻ z : ℂ in s ∩ {z : ℂ | z.im < 0}, ENNReal.ofReal (density m z ^ 2)) =
    (∫⁻ z : ℂ in s, ENNReal.ofReal (density m z ^ 2)) := by
  have hme : MeasurableSet (s ∩ {z : ℂ | z.im < 0}) :=
    hs.inter (isOpen_lt Complex.continuous_im continuous_const).measurableSet
  have hd : Disjoint (s ∩ {z : ℂ | 0 < z.im}) (s ∩ {z : ℂ | z.im < 0}) :=
    disjoint_left.mpr (fun z x y => (not_lt.mpr (show 0 < z.im from x.2).le) y.2)
  have hne : ∀ᵐ z : ℂ, z.im ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using volume_im_zero
  have he : ((s ∩ {z : ℂ | 0 < z.im}) ∪ (s ∩ {z : ℂ | z.im < 0})) =ᵐ[volume] s := by
    filter_upwards [hne] with z hz
    apply propext
    simp only [mem_union,mem_inter_iff,mem_ofPred_eq,← and_or_left]
    exact and_iff_left (Ne.lt_or_gt hz.symm)
  rw [← lintegral_union hme hd,Measure.restrict_congr_set he]

variable [Finite ι] [MeasurableSpace (Sewn hL ha hb)] [BorelSpace (Sewn hL ha hb)]
    {P : Patch (Sewn hL ha hb)} {D E : Set ℍ}

def raw (hL : 0 < L) (ha : DisjointCuts (translates X a) L)
    (hb : DisjointCuts (translates Y b) L) [MeasurableSpace (Sewn hL ha hb)] (D E : Set ℍ) :=
  donor (fromLeft hL ha hb) D + donor (fromRight hL ha hb) E

theorem Good.raw_slice (h : P.Good) (hx : L ≤ sys X) (hy : L ≤ sys Y)
    (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L)
    (hD : IsFundamentalDomain X.Γ D volume) (hE : IsFundamentalDomain Y.Γ E volume)
    (hs : MeasurableSet s) (ht : s ⊆ P.e.target) :
    raw hL ha hb D E (P.e.symm '' s) = ∫⁻ z : ℂ in s, ENNReal.ofReal (density P.m z ^ 2) := by
  have hms := measurable_chart_image P.e.symm hs ht
  rw [raw,Measure.add_apply]
  rcases h with ⟨w,h⟩|⟨w,h⟩|⟨i,h⟩
  · have hr : donor (fromRight hL ha hb) E (P.e.symm '' s) = 0 := by
      apply donor_zero hL hy sb _ hE hms
      rintro y hyo ⟨z,hz,he⟩
      have hmem : fromPlane (fromRight hL ha hb) y ∈ range (fromLeft hL ha hb) :=
        he ▸ (h.models (ht hz)).mem
      exact hyo ((right_on_cut hL ha hb (canonicalLift _ _ y)).mpr hmem)
    rw [hr,add_zero]
    exact donor_slice hL hx sa _ hD (left_eq hL ha hb) hs ht hs Subset.rfl h.2.2.1
      (fun e => ((by decide : (1:ℕ) ≠ 2) (h.1.symm.trans e)).elim) (fun _ hz => h.models (ht hz))
      (fun _ hz _ _ _ => hz)
  · have hl : donor (fromLeft hL ha hb) D (P.e.symm '' s) = 0 := by
      apply donor_zero hL hx sa _ hD hms
      rintro x hxo ⟨z,hz,he⟩
      have hmem : fromPlane (fromLeft hL ha hb) x ∈ range (fromRight hL ha hb) :=
        he ▸ (h.models (ht hz)).mem
      exact hxo ((left_on_cut hL ha hb (canonicalLift _ _ x)).mpr hmem)
    rw [hl,zero_add]
    exact donor_slice hL hy sb _ hE (right_eq hL ha hb) hs ht hs Subset.rfl h.2.2.1
      (fun e => ((by decide : (1:ℕ) ≠ 2) (h.1.symm.trans e)).elim) (fun _ hz => h.models (ht hz))
      (fun _ hz _ _ _ => hz)
  · have up (z : ℂ) (hz : z ∈ s) (hi : 0 ≤ z.im) :
        P.Models (fromLeft hL ha hb) (a i) z :=
      models_of_develops h.2.2.1 ⟨P.target ▸ ht hz,hi⟩
    have dn (z : ℂ) (hz : z ∈ s) (hi : z.im ≤ 0) :
        P.Models (fromRight hL ha hb) (b i) z :=
      models_of_develops h.2.2.2.1 ⟨P.target ▸ ht hz,hi⟩
    refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (halves_integral P.m hs)
    · apply donor_slice hL hx sa _ hD (left_eq hL ha hb) hs ht
        (hs.inter (isOpen_lt continuous_const Complex.continuous_im).measurableSet)
        inter_subset_left h.2.2.2.2.1
      · intro _ z hz hne
        have hn : 0 < (-z).im := hne.2
        rw [Complex.neg_im] at hn
        exact (not_lt.mpr (show 0 < z.im from hz.2).le) (neg_pos.mp hn)
      · exact fun z hz => up z hz.1 (show 0 < z.im from hz.2).le
      · intro z hz x hxo he
        refine ⟨hz,show 0 < z.im from lt_of_not_ge fun hi => ?_⟩
        exact hxo ((left_on_cut hL ha hb x).mpr (he.symm ▸ (dn z hz hi).mem))
    · apply donor_slice hL hy sb _ hE (right_eq hL ha hb) hs ht
        (hs.inter (isOpen_lt Complex.continuous_im continuous_const).measurableSet)
        inter_subset_left h.2.2.2.2.2.1
      · intro _ z hz hne
        have hn : (-z).im < 0 := hne.2
        rw [Complex.neg_im] at hn
        exact (not_lt.mpr (show z.im < 0 from hz.2).le) (neg_neg_iff_pos.mp hn)
      · exact fun z hz => dn z hz.1 (show z.im < 0 from hz.2).le
      · intro z hz y hyo he
        refine ⟨hz,show z.im < 0 from lt_of_not_ge fun hi => ?_⟩
        exact hyo ((right_on_cut hL ha hb y).mpr (he.symm ▸ (up z hz hi).mem))

theorem raw_exists {κ : Type} (C : Charts (Sewn hL ha hb) κ)
    (hc : ∀ j, ∃ P : Patch (Sewn hL ha hb), P.Good ∧ C.chart j = P.e ∧
      C.order j = P.m ∧ C.radius j = P.r)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hx : L ≤ sys X) (hy : L ≤ sys Y)
    (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L) :
    ∃ μ₀ : Measure (Sewn hL ha hb), IsFiniteMeasure μ₀ ∧ C.RawArea μ₀ ∧
      μ₀.real univ = 4 * Real.pi * ((p:ℝ)-1) + 4 * Real.pi * ((q:ℝ)-1) := by
  obtain ⟨D,hD,hD',hDp⟩ := donor_domain X hp
  obtain ⟨E,hE,hE',hEq⟩ := donor_domain Y hq
  have h : raw hL ha hb D E univ = volume D + volume E := by
    rw [raw,Measure.add_apply,donor_total hL sa,donor_total hL sb]
  refine ⟨raw hL ha hb D E,⟨?_⟩,?_,?_⟩
  · rw [h]
    exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hD',lt_top_iff_ne_top.mpr hE'⟩
  · intro j s hs ht
    obtain ⟨P,hg,he,hm,_⟩ := hc j
    rw [he] at ht
    rw [he,hm]
    exact hg.raw_slice hx hy sa sb hD hE hs ht
  · rw [measureReal_def,h,ENNReal.toReal_add hD' hE',hDp,hEq]

end EveryGenus37.Banks.Patch
