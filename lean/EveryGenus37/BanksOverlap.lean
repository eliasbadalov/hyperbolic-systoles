import EveryGenus37.BanksPatch
import EveryGenus37.BanksConnected

/-! The local developments have a single relative frame on each
overlap. At a seam the normalized frames agree on both half disks. -/

open Set Metric Density Topology Filter
open scoped Classical UpperHalfPlane
noncomputable section
namespace EveryGenus37.Banks.Patch
open Slit Conformal

variable {p q : ℕ} {ι Z : Type} [TopologicalSpace Z] {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L : ℝ} {hL : 0 < L}
    {ha : DisjointCuts (translates X a) L} {hb : DisjointCuts (translates Y b) L}
    {P Q : Patch Z} {z v : ℂ} {w w' : Frames}

def Meets (P Q : Patch Z) (z v : ℂ) : Prop :=
  z ∈ P.e.target ∧ v ∈ Q.e.target ∧ P.e.symm z = Q.e.symm v

def Aligned (P Q : Patch Z) (γ : Frames) : Prop :=
  ∀ z v, P.Meets Q z v → Q.point 1 v = γ • P.point 1 z

theorem Meets.symm (h : P.Meets Q z v) : Q.Meets P v z := ⟨h.2.1,h.1,h.2.2.symm⟩

theorem Aligned.symm {γ : Frames} (h : P.Aligned Q γ) : Q.Aligned P γ⁻¹ := by
  intro v z hz
  rw [h z v hz.symm,inv_smul_smul]

theorem deck_dist (γ : X.Γ) (x y : ℍ) : dist (γ • x) (γ • y) = dist x y :=
  dist_smul (γ : Frames) x y

theorem same_donor (hX : L ≤ sys X)
    (hP : P.Small L w) (hQ : Q.Small L w') (h : P.Meets Q z v)
    (hall : ∀ z v, P.Meets Q z v → ∃ γ : X.Γ, Q.point w' v = γ • P.point w z) :
    ∃ γ : Frames, P.Aligned Q γ := by
  obtain ⟨γ,hγ⟩ := hall z v h
  refine ⟨w'⁻¹ * ((γ : Frames) * w),?_⟩
  intro u y h'
  obtain ⟨δ,hδ⟩ := hall u y h'
  have he : γ⁻¹ * δ = 1 := by
    by_contra hn
    have hd := Transfer.lower hX (γ⁻¹ * δ) hn (P.point w u)
    rw [mul_smul,← hδ,← deck_dist γ,smul_inv_smul] at hd
    have hp := small_pair hP h'.1 h.1
    rw [← deck_dist γ,← hγ] at hp
    have hq := small_pair hQ h.2.1 h'.2.1
    linarith [dist_triangle (γ • P.point w u) (Q.point w' v) (Q.point w' y),dist_nonneg
      (x := Q.point w' v) (y := Q.point w' y)]
  have heg := inv_mul_eq_one.mp he
  subst δ
  change Q.point w' y = (γ : Frames) • P.point w u at hδ
  rw [Q.normalize w',P.normalize w] at hδ
  rw [mul_smul,mul_smul,← hδ,inv_smul_smul]

theorem Models.link {proj : C(Sheet X a L,Z)}
    (he : ∀ x y, proj x = proj y ↔ ∃ γ : X.Γ, deck X a L γ y = x)
    (hp : P.Models proj w z) (hq : Q.Models proj w' v) (h : P.Meets Q z v) :
    ∃ γ : X.Γ, Q.point w' v = γ • P.point w z := by
  obtain ⟨x,hx,hx'⟩ := hp
  obtain ⟨y,hy,hy'⟩ := hq
  obtain ⟨γ,hγ⟩ := (he y x).mp (hy.trans (h.2.2.symm.trans hx.symm))
  exact ⟨γ,by rw [← hy',← hx',← hγ,deck_fst]⟩

theorem Models.axis {proj : C(Sheet X a L,Z)} {i : ι}
    (hL : 0 < L) (sa : Spaced (translates X a) L)
    (ht : P.t ∈ Icc 0 (L/2)) (hd : P.m = 2 → P.t = tip L P.d)
    (hs : P.Small L (a i)) (hz : z ∈ P.e.target)
    (hm : P.Models proj (a i) z)
    (ho : ∀ x, proj x = P.e.symm z → x.val.1 ∈ cuts (translates X a) L) : z.im = 0 := by
  obtain ⟨x,hx,hx'⟩ := hm
  obtain ⟨j,t,ht',hj⟩ := mem_iUnion.mp (ho x hx)
  have hi : j = (i,1) := by
    by_contra hn
    have hdist : dist x.val.1 (path (translates X a (i,1)) P.t) < L/16 := by
      rw [hx']
      simpa only [translates,Subgroup.coe_one,one_mul] using small_dist hs hz
    exact clear_near sa ht hdist _ hn _ ht' hj.symm
  rw [hi] at hj
  have hh : P.point (a i) z = path (a i) t := by
    rw [← hx',← hj]
    simp [translates]
  have hc := hs z (P.mem.mp hz).le
  unfold point at hh
  rcases P.order with h|h
  · rw [h,pow_one] at hc hh
    exact ((axis_eq_iff hc.1).mp hh).1
  · rw [h,hd h] at hc hh
    exact (square_on_slit hL hc).mp ⟨_,ht',hh⟩

theorem seam_link {i j : ι} (sa : Spaced (translates X a) L)
    (ht : P.t ∈ Icc 0 (L/2)) (ht' : Q.t ∈ Icc 0 (L/2))
    (hp : P.Small L (a i)) (hq : Q.Small L (a j)) (h : P.Meets Q z v)
    (he : ∃ γ : X.Γ, Q.point (a j) v = γ • P.point (a i) z) :
    i = j ∧ |P.t-Q.t| < L/8 ∧ Q.point 1 v = P.point 1 z := by
  obtain ⟨γ,hγ⟩ := he
  have hx := small_dist hp h.1
  rw [← deck_dist γ,← hγ] at hx
  have hy := small_dist hq h.2.1
  have hdist : dist (γ • path (a i) P.t) (path (a j) Q.t) < L/8 := by
    linarith [dist_triangle_left (γ • path (a i) P.t) (path (a j) Q.t) (Q.point (a j) v)]
  have hit : (i,γ) = (j,(1 : X.Γ)) := by
    by_contra hn
    have hh := sa _ _ hn _ ht _ ht'
    simp only [translates,Subgroup.coe_one,one_mul,path,mul_smul] at hh
    change L/4 ≤ dist (γ • path (a i) P.t) (path (a j) Q.t) at hh
    linarith [dist_nonneg (x := γ • path (a i) P.t) (y := path (a j) Q.t)]
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
  rw [one_smul,path_isometry,Real.dist_eq] at hdist
  rw [one_smul,Q.normalize (a i),P.normalize (a i)] at hγ
  exact ⟨rfl,hdist,MulAction.injective (a i) hγ⟩

variable {P Q : Patch (Sewn hL ha hb)} {i j : ι}

theorem Across.left (h : P.Across i)
    (sb : Spaced (translates Y b) L)
    (hz : z ∈ P.e.target) (hm : P.e.symm z ∈ range (fromLeft hL ha hb)) :
    P.Models (fromLeft hL ha hb) (a i) z := by
  have hr : z ∈ ball (0:ℂ) P.r := P.target ▸ hz
  rcases le_total 0 z.im with hi|hi
  · exact models_of_develops h.2.2.1 ⟨hr,hi⟩
  have hc : P.Models (fromRight hL ha hb) (b i) z :=
    models_of_develops h.2.2.2.1 ⟨hr,hi⟩
  have he := hc.axis hL sb h.1 h.2.1 h.2.2.2.2.2.1 hz (fun x hx =>
    (right_on_cut hL ha hb x).mpr (hx.symm ▸ hm))
  exact models_of_develops h.2.2.1 ⟨hr,he.ge⟩

theorem Across.right (h : P.Across i) (sa : Spaced (translates X a) L)
    (hz : z ∈ P.e.target) (hm : P.e.symm z ∈ range (fromRight hL ha hb)) :
    P.Models (fromRight hL ha hb) (b i) z := by
  have hr : z ∈ ball (0:ℂ) P.r := P.target ▸ hz
  rcases le_total z.im 0 with hi|hi
  · exact models_of_develops h.2.2.2.1 ⟨hr,hi⟩
  have hc : P.Models (fromLeft hL ha hb) (a i) z :=
    models_of_develops h.2.2.1 ⟨hr,hi⟩
  have he := hc.axis hL sa h.1 h.2.1 h.2.2.2.2.1 hz (fun x hx =>
    (left_on_cut hL ha hb x).mpr (hx.symm ▸ hm))
  exact models_of_develops h.2.2.2.1 ⟨hr,he.le⟩

theorem Across.link (hp : P.Across i) (hq : Q.Across j) (sa : Spaced (translates X a) L)
    (sb : Spaced (translates Y b) L) (h : P.Meets Q z v) :
    i = j ∧ |P.t-Q.t| < L/8 ∧ Q.point 1 v = P.point 1 z := by
  rcases sewn_cases hL ha hb (P.e.symm z) with hx|hy
  · exact seam_link sa hp.1 hq.1 hp.2.2.2.2.1 hq.2.2.2.2.1 h
      (Models.link (left_eq hL ha hb) (hp.left sb h.1 hx) (hq.left sb h.2.1 (h.2.2 ▸ hx)) h)
  · exact seam_link sb hp.1 hq.1 hp.2.2.2.2.2.1 hq.2.2.2.2.2.1 h
      (Models.link (right_eq hL ha hb) (hp.right sa h.1 hy) (hq.right sa h.2.1 (h.2.2 ▸ hy)) h)

theorem Across.tips (hp : P.Across i) (hq : Q.Across j) (sa : Spaced (translates X a) L)
    (sb : Spaced (translates Y b) L) (h : P.Meets Q z v) (mp : P.m = 2) (mq : Q.m = 2) :
    i = j ∧ P.d = Q.d := by
  obtain ⟨e,h',_⟩ := hp.link hq sa sb h
  refine ⟨e,?_⟩
  rw [hp.2.1 mp,hq.2.1 mq] at h'
  cases hp' : P.d <;> cases hq' : Q.d <;> try rfl
  all_goals
    rw [hp',hq'] at h'
    simp [tip,abs_of_pos (half_pos hL)] at h'
    exfalso
    linarith

theorem left_aligned (hX : L ≤ sys X) (sb : Spaced (translates Y b) L)
    (h : P.Meets Q z v) (hp : P.Outer (fromLeft hL ha hb) w) (hq : Q.Good) :
    ∃ γ : Frames, P.Aligned Q γ := by
  rcases hq with ⟨u,hq⟩|⟨u,hq⟩|⟨j,hq⟩
  · exact same_donor hX hp.2.2.1 hq.2.2.1 h (fun _ _ k =>
      Models.link (left_eq hL ha hb) (hp.models k.1) (hq.models k.2.1) k)
  · obtain ⟨x,hx,hx'⟩ := hp.models h.1
    have hmem := (hq.models h.2.1).mem
    rw [← h.2.2,← hx,← left_on_cut] at hmem
    rw [hx'] at hmem
    exact (hp.2.2.2 z (P.mem.mp h.1).le hmem).elim
  · exact same_donor hX hp.2.2.1 hq.2.2.2.2.1 h (fun _ _ k =>
      Models.link (left_eq hL ha hb) (hp.models k.1)
        (hq.left sb k.2.1 (k.2.2 ▸ (hp.models k.1).mem)) k)

theorem right_aligned (hY : L ≤ sys Y) (sa : Spaced (translates X a) L)
    (h : P.Meets Q z v) (hp : P.Outer (fromRight hL ha hb) w) (hq : Q.Good) :
    ∃ γ : Frames, P.Aligned Q γ := by
  rcases hq with ⟨u,hq⟩|⟨u,hq⟩|⟨j,hq⟩
  · obtain ⟨y,hy,hy'⟩ := hp.models h.1
    have hmem := (hq.models h.2.1).mem
    rw [← h.2.2,← hy,← right_on_cut] at hmem
    rw [hy'] at hmem
    exact (hp.2.2.2 z (P.mem.mp h.1).le hmem).elim
  · exact same_donor hY hp.2.2.1 hq.2.2.1 h (fun _ _ k =>
      Models.link (right_eq hL ha hb) (hp.models k.1) (hq.models k.2.1) k)
  · exact same_donor hY hp.2.2.1 hq.2.2.2.2.2.1 h (fun _ _ k =>
      Models.link (right_eq hL ha hb) (hp.models k.1)
        (hq.right sa k.2.1 (k.2.2 ▸ (hp.models k.1).mem)) k)

theorem Good.aligned (hp : P.Good) (hq : Q.Good) (hX : L ≤ sys X) (hY : L ≤ sys Y)
    (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L)
    (h : P.Meets Q z v) : ∃ γ : Frames, P.Aligned Q γ := by
  rcases hp with ⟨u,hp⟩|⟨u,hp⟩|⟨i,hp⟩
  · exact left_aligned hX sb h hp hq
  · exact right_aligned hY sa h hp hq
  have hg : P.Good := Or.inr (Or.inr ⟨i,hp⟩)
  rcases hq with ⟨u,hq⟩|⟨u,hq⟩|⟨j,hq⟩
  · obtain ⟨γ,hγ⟩ := left_aligned hX sb h.symm hq hg
    exact ⟨_,hγ.symm⟩
  · obtain ⟨γ,hγ⟩ := right_aligned hY sa h.symm hq hg
    exact ⟨_,hγ.symm⟩
  · exact ⟨1,fun _ _ h' => by rw [one_smul]; exact (hp.link hq sa sb h').2.2⟩

theorem meets_of_transition (h : z ∈ (P.e.symm.trans Q.e).source) :
    P.Meets Q z ((P.e.symm.trans Q.e) z) :=
  ⟨h.1,Q.e.map_source h.2,(Q.e.left_inv h.2).symm⟩

theorem Good.transition (hp : P.Good) (hq : Q.Good) (hX : L ≤ sys X) (hY : L ≤ sys Y)
    (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L)
    (h : z ∈ (P.e.symm.trans Q.e).source)
    (hreg : Q.m = 1 ∨ (P.e.symm.trans Q.e) z ≠ 0) :
    let g := P.e.symm.trans Q.e
    DifferentiableAt ℂ g z ∧ ‖deriv g z‖ * density Q.m (g z) = density P.m z := by
  let g := P.e.symm.trans Q.e
  have hm := meets_of_transition (P := P) (Q := Q) h
  obtain ⟨γ,hγ⟩ := hp.aligned hq hX hY sa sb hm
  exact change (w := 1) (w' := 1) (t := P.t) (t' := Q.t) (b := P.d) (b' := Q.d)
    (γ := γ) (g.continuousAt h) P.order Q.order (unit hm.1) (unit hm.2.1) hreg
    ((g.open_source.eventually_mem h).mono fun _ hx =>
      hγ _ _ (meets_of_transition hx))

end EveryGenus37.Banks.Patch
