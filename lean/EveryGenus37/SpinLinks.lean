import EveryGenus37.SpinBanks

/-! Signed changes of normalized frames. Triple products are forced
by the free donor action on either of the two closed sheets. -/
open Set Metric Density Topology Filter
open scoped Classical UpperHalfPlane
noncomputable section
namespace EveryGenus37.Banks.Patch
open Slit Conformal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {p q : ℕ} {ι : Type} {X : Surface p} {Y : Surface q}
    {a b : ι → Frames} {L : ℝ} {hL : 0 < L}
    {ha : DisjointCuts (translates X a) L} {hb : DisjointCuts (translates Y b) L}
    {P Q R : Patch (Sewn hL ha hb)} {z v : ℂ}


def Represents (X : Surface p) (u u' g : Frames) : Prop :=
  ∃ γ : X.Γ, g = u'⁻¹ * ((γ : Frames) * u)

theorem Represents.mul {u v w g k : Frames}
    (h : Represents X v w g) (h' : Represents X u v k) : Represents X u w (g*k) := by
  obtain ⟨γ,rfl⟩ := h
  obtain ⟨δ,rfl⟩ := h'
  refine ⟨γ*δ,?_⟩
  rw [Subgroup.coe_mul]
  group

theorem Represents.unique {u v g k : Frames} {x : ℍ}
    (h : Represents X u v g) (h' : Represents X u v k) (he : g • x = k • x) : g = k := by
  obtain ⟨γ,rfl⟩ := h
  obtain ⟨δ,rfl⟩ := h'
  simp only [mul_smul] at he
  have h1 : γ • (u • x) = δ • (u • x) := MulAction.injective v⁻¹ he
  have heq : δ⁻¹ * γ = 1 := X.free _ (u • x) (by rw [mul_smul,h1,inv_smul_smul])
  rw [inv_mul_eq_one.mp heq]

theorem link_donor {Z : Type} [TopologicalSpace Z] {P Q : Patch Z} {w w' : Frames}
    (hX : L ≤ sys X) (hP : P.Small L w) (hQ : Q.Small L w') (h : P.Meets Q z v)
    (hall : ∀ z v, P.Meets Q z v → ∃ γ : X.Γ, Q.point w' v = γ • P.point w z) :
    ∃ g : Frames, P.Aligned Q g ∧ Represents X w w' g := by
  obtain ⟨γ,hγ⟩ := hall z v h
  refine ⟨w'⁻¹ * ((γ : Frames) * w),?_,γ,rfl⟩
  intro u y h'
  obtain ⟨δ,hδ⟩ := hall u y h'
  have he : γ⁻¹ * δ = 1 := by
    by_contra hn
    have hd := Transfer.lower hX (γ⁻¹ * δ) hn (P.point w u)
    rw [mul_smul,← hδ] at hd
    change L ≤ dist (P.point w u) ((γ : Frames)⁻¹ • Q.point w' y) at hd
    rw [← dist_smul (γ : Frames),smul_inv_smul] at hd
    have hp := small_pair hP h'.1 h.1
    change Q.point w' v = (γ : Frames) • P.point w z at hγ
    rw [← dist_smul (γ : Frames),← hγ] at hp
    have hq := small_pair hQ h.2.1 h'.2.1
    linarith [dist_triangle ((γ : Frames) • P.point w u) (Q.point w' v) (Q.point w' y),dist_nonneg
      (x := Q.point w' v) (y := Q.point w' y)]
  have heg := inv_mul_eq_one.mp he
  subst δ
  change Q.point w' y = (γ : Frames) • P.point w u at hδ
  rw [Q.normalize w',P.normalize w] at hδ
  rw [mul_smul,mul_smul,← hδ,inv_smul_smul]

variable (D : P.Sides) (E : Q.Sides) (G : R.Sides)
def Signed (D : P.Sides) (E : Q.Sides) (g : Frames) : Prop :=
  P.Aligned Q g ∧
  (∀ z v, P.Meets Q z v → P.e.symm z ∈ range (fromLeft hL ha hb) → Represents X D.l E.l g) ∧
  (∀ z v, P.Meets Q z v → P.e.symm z ∈ range (fromRight hL ha hb) → Represents Y D.r E.r g)

theorem signed_exists (hX : L ≤ sys X) (hY : L ≤ sys Y)
    (sa : Spaced (translates X a) L) (sb : Spaced (translates Y b) L) :
    ∃ g, Signed D E g := by
  by_cases h : ∃ z v, P.Meets Q z v
  · obtain ⟨z,v,h⟩ := h
    by_cases hl : ∃ z v, P.Meets Q z v ∧ P.e.symm z ∈ range (fromLeft hL ha hb)
    · by_cases hr : ∃ z v, P.Meets Q z v ∧ P.e.symm z ∈ range (fromRight hL ha hb)
      · obtain ⟨x,y,k,hx⟩ := hl
        obtain ⟨u,w,j,hu⟩ := hr
        obtain ⟨i,hi,hil,hir⟩ := D.both ⟨_,k.1,hx⟩ ⟨_,j.1,hu⟩
        obtain ⟨l,hj,hjl,hjr⟩ := E.both ⟨_,k.2.1,k.2.2 ▸ hx⟩ ⟨_,j.2.1,j.2.2 ▸ hu⟩
        obtain rfl := (hi.link hj sa sb h).1
        refine ⟨1,fun _ _ m => by rw [one_smul]; exact (hi.link hj sa sb m).2.2,
          fun _ _ _ _ => ⟨1,by simp [hil,hjl]⟩,fun _ _ _ _ => ⟨1,by simp [hir,hjr]⟩⟩
      have left (u w) (m : P.Meets Q u w) : P.e.symm u ∈ range (fromLeft hL ha hb) :=
        (sewn_cases hL ha hb _).resolve_right fun e => hr ⟨_,_,m,e⟩
      obtain ⟨g,hg,ht⟩ := link_donor hX (D.left sb h.1 (left _ _ h)).1
        (E.left sb h.2.1 (h.2.2 ▸ left _ _ h)).1 h
        (fun _ _ m => Models.link (left_eq hL ha hb) (D.left sb m.1 (left _ _ m)).2.1
          (E.left sb m.2.1 (m.2.2 ▸ left _ _ m)).2.1 m)
      exact ⟨g,hg,fun _ _ _ _ => ht,fun _ _ m e => (hr ⟨_,_,m,e⟩).elim⟩
    have right (u w) (m : P.Meets Q u w) : P.e.symm u ∈ range (fromRight hL ha hb) :=
      (sewn_cases hL ha hb _).resolve_left fun e => hl ⟨_,_,m,e⟩
    obtain ⟨g,hg,ht⟩ := link_donor hY (D.right sa h.1 (right _ _ h)).1
      (E.right sa h.2.1 (h.2.2 ▸ right _ _ h)).1 h
      (fun _ _ m => Models.link (right_eq hL ha hb) (D.right sa m.1 (right _ _ m)).2.1
        (E.right sa m.2.1 (m.2.2 ▸ right _ _ m)).2.1 m)
    exact ⟨g,hg,fun _ _ m e => (hl ⟨_,_,m,e⟩).elim,fun _ _ _ _ => ht⟩
  exact ⟨1,fun _ _ m => (h ⟨_,_,m⟩).elim,fun _ _ m => (h ⟨_,_,m⟩).elim,
    fun _ _ m => (h ⟨_,_,m⟩).elim⟩

variable {D E G}
theorem Signed.triple {g k t : Frames} {u : ℂ}
    (hg : Signed D E g) (hk : Signed E G k) (ht : Signed D G t)
    (h : P.Meets Q z v) (h' : Q.Meets R v u) : k * g = t := by
  have m : P.Meets R z u := ⟨h.1,h'.2.1,h.2.2.trans h'.2.2⟩
  have he : (k*g) • P.point 1 z = t • P.point 1 z := by
    rw [mul_smul,← hg.1 _ _ h,← hk.1 _ _ h',← ht.1 _ _ m]
  rcases sewn_cases hL ha hb (P.e.symm z) with hl|hr
  · exact ((hk.2.1 _ _ h' (h.2.2 ▸ hl)).mul (hg.2.1 _ _ h hl)).unique (ht.2.1 _ _ m hl) he
  · exact ((hk.2.2 _ _ h' (h.2.2 ▸ hr)).mul (hg.2.2 _ _ h hr)).unique (ht.2.2 _ _ m hr) he

end EveryGenus37.Banks.Patch
