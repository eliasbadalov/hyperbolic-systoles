import Density.SignLifts
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

open NumberField Module Matrix
open scoped NumberField MatrixGroups Classical
noncomputable section
namespace Density.Layout
variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]
    {D : ℕ} {v : Layout k E D} {m z y : 𝓞 E} {a b : v.Choices}

theorem level_at (v : Layout k E D) (m : 𝓞 E) (p : v.S) (g : E ≃ₐ[k] E) :
    levelIdeal D m ≤ v.place p g := by
  intro w hw
  have hd := (dvd_mul_of_dvd_left (v.divides p) m).trans (Ideal.mem_span_singleton.mp hw)
  have hh := ((v.plan p).orbit.test w 1).mp (by rwa [pow_one]) g
  have ht := ((v.plan p).orbit.translated g w 1).mpr hh
  rwa [pow_one] at ht

theorem two_not_mem (v : Layout k E D) (p : v.S) (g : E ≃ₐ[k] E) :
    (2:𝓞 E) ∉ v.place p g := by
  intro h
  let o := (v.plan p).orbit
  have he := (o.translated g 2 1).mp (by rw [pow_one]; exact h)
  rw [map_ofNat] at he
  have := o.residue_char 1
  have h' : ((2:ℕ) : 𝓞 E ⧸ o.Q^1) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (o.Q^1)), Ideal.Quotient.eq_zero_iff_mem]
    simpa using he
  have hd := (CharP.cast_eq_zero_iff _ (p.val^1) 2).mp h'
  rw [pow_one] at hd
  exact Nat.not_dvd_of_pos_of_lt (by decide) (v.odd p) hd

theorem Represents.recover (hz : v.Represents m a z) (hy : v.Represents m b y)
    (he : z-y ∈ levelIdeal D m) : a = b := by
  have hs (p : v.S) (g : E ≃ₐ[k] E) : a (v.atBit p g) = b (v.atBit p g) := by
    have ht : signValue (a (v.atBit p g)) - signValue (b (v.atBit p g)) ∈ v.place p g := by
      rw [← Ideal.Quotient.eq, ← Ideal.Quotient.eq.mpr (hz.sign p g),
        ← Ideal.Quotient.eq.mpr (hy.sign p g)]
      exact Ideal.Quotient.eq.mpr (v.level_at m p g he)
    cases ha : a (v.atBit p g) <;> cases hb : b (v.atBit p g) <;> try rfl
    · exact (v.two_not_mem p g (by simpa [ha,hb,signValue,one_add_one_eq_two] using ht)).elim
    · have h' := (v.place p g).neg_mem ht
      exact (v.two_not_mem p g (by simpa [ha,hb,signValue,one_add_one_eq_two] using h')).elim
  funext ⟨p,i⟩
  obtain ⟨g,hg⟩ := (v.plan p).rows.index.surjective (false,i)
  simpa only [atBit, hg] using hs p g

variable {R : Type} [CommRing R] (e : R ≃+* (𝓞 E ⧸ levelIdeal D m))

def project : 𝓞 E →+* R := e.symm.toRingHom.comp (Ideal.Quotient.mk _)

omit [NumberField E] in
lemma project_eq (x y : 𝓞 E) : project e x = project e y ↔ x-y ∈ levelIdeal D m :=
  e.symm.injective.eq_iff.trans Ideal.Quotient.eq

theorem Represents.project_sq (h : v.Fits m) (hz : v.Represents m a z) :
    (project e z)^2 = 1 := by
  change (e.symm (Ideal.Quotient.mk _ z))^2 = 1
  rw [← map_pow, hz.sq h, map_one]

/-- The actual subgroup in the reduction of the norm-one group. -/
def signs (h : v.Fits m) : Subgroup SL(2,R) where
  carrier := {A | ∃ a z, v.Represents m a z ∧ A.val = Matrix.scalar _ (project e z)}
  one_mem' := ⟨_,1,represents_one v m,by rw [map_one,map_one]; rfl⟩
  mul_mem' := by
    rintro A B ⟨a,x,hx,ha⟩ ⟨b,y,hy,hb⟩
    refine ⟨_,_,hx.mul hy,?_⟩
    change A.val * B.val = _
    rw [ha,hb,map_mul,map_mul]
  inv_mem' := by
    rintro A ⟨a,x,hx,ha⟩
    have hsq : A*A = 1 := by
      apply Subtype.ext
      change A.val * A.val = 1
      rw [ha, ← map_mul, ← pow_two, hx.project_sq e h, map_one]
    rw [inv_eq_of_mul_eq_one_right hsq]
    exact ⟨a,x,hx,ha⟩

theorem signs_card (h : v.Fits m) :
    Nat.card (signs e h) = 2^Nat.card v.Bit := by
  choose z hz using represents_exists h
  have det (a : v.Choices) : (Matrix.scalar (Fin 2) (project e (z a))).det = 1 := by
    simpa [Matrix.det_fin_two, Matrix.scalar_apply, pow_two] using (hz a).project_sq e h
  let f : v.Choices → signs e h := fun a =>
    ⟨⟨_, det a⟩,a,z a,hz a,rfl⟩
  have hi : Function.Injective f := by
    intro a b he
    have he' : Matrix.scalar (Fin 2) (project e (z a)) = Matrix.scalar _ (project e (z b)) :=
      congrArg (fun M : signs e h => M.val.val) he
    exact (hz a).recover (hz b) ((project_eq e _ _).mp (Matrix.scalar_inj.mp he'))
  have hs : Function.Surjective f := by
    rintro ⟨M,a,x,hx,hm⟩
    refine ⟨a,Subtype.ext (Subtype.ext ?_)⟩
    change Matrix.scalar _ (project e (z a)) = M.val
    rw [hm, (project_eq e _ _).mpr ((hz a).unique h hx)]
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩), Choices, Nat.card_fun, bool_count]

end Density.Layout
