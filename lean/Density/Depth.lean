import Density.SignGroup

open NumberField Matrix
open scoped NumberField MatrixGroups
namespace Density

/-- Depth doubles even when J is not principal. -/
theorem trace_in_square {R : Type*} [CommRing R] (J : Ideal R)
    {a b c d η x : R} (hη : η^2 = 1) (ha : a-η ∈ J) (hb : b ∈ J)
    (hc : c ∈ J) (hd : d-η ∈ J) (hdet : a*d-b*c-1 ∈ J^2)
    (hx : x-(a+d) ∈ J^2) : x-2*η ∈ J^2 := by
  have he : x-2*η = x-(a+d) + η*((a*d-b*c-1) - (a-η)*(d-η) + b*c) := by
    linear_combination (η - a - d) * hη
  rw [he, pow_two]
  rw [pow_two] at hdet hx
  exact Ideal.add_mem _ hx (Ideal.mul_mem_left _ _ (Ideal.add_mem _
    (Ideal.sub_mem _ hdet (Ideal.mul_mem_mul ha hd)) (Ideal.mul_mem_mul hb hc)))

namespace Layout
variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]
    {D : ℕ} {m x : 𝓞 E} {R : Type} [CommRing R] {e : R ≃+* (𝓞 E ⧸ levelIdeal D m)}
    {M : SL(2,R)}

/-- An integral matrix lift of the determinant and trace at the second
level. Only the lift at the first level needs to agree with reduction. -/
structure Lift (e : R ≃+* (𝓞 E ⧸ levelIdeal D m)) (M : SL(2,R)) (x : 𝓞 E) where
  a : 𝓞 E
  b : 𝓞 E
  c : 𝓞 E
  d : 𝓞 E
  red : !![project e a, project e b; project e c, project e d] = M.val
  trace : x-(a+d) ∈ levelIdeal D m ^ 2
  det : a*d-b*c-1 ∈ levelIdeal D m ^ 2

omit [NumberField E] in
theorem Lift.depth (u : Lift e M x) {z η : 𝓞 E}
    (he : M.val = Matrix.scalar _ (project e z))
    {J : Ideal (𝓞 E)} (hj : levelIdeal D m ≤ J) (hz : z-η ∈ J) (hη : η^2 = 1) :
    x-2*η ∈ J^2 := by
  have hd : levelIdeal D m ^ 2 ≤ J^2 := by rw [pow_two,pow_two]; exact Ideal.mul_mono hj hj
  have hr := u.red.trans he
  have hdiag (i : Fin 2) := congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A i i) hr
  have ha : project e u.a = project e z := by simpa [Matrix.scalar_apply] using hdiag 0
  have hb : project e u.b = project e 0 := by
    simpa [Matrix.scalar_apply] using congrArg
      (fun A : Matrix (Fin 2) (Fin 2) R => A 0 1) hr
  have hc : project e u.c = project e 0 := by
    simpa [Matrix.scalar_apply] using congrArg
      (fun A : Matrix (Fin 2) (Fin 2) R => A 1 0) hr
  have hh : project e u.d = project e z := by simpa [Matrix.scalar_apply] using hdiag 1
  refine trace_in_square J hη ?_ ?_ ?_ ?_ (hd u.det) (hd u.trace)
  · rw [← sub_add_sub_cancel u.a z]
    exact J.add_mem (hj ((project_eq e _ _).mp ha)) hz
  · simpa using hj ((project_eq e _ _).mp hb)
  · simpa using hj ((project_eq e _ _).mp hc)
  · rw [← sub_add_sub_cancel u.d z]
    exact J.add_mem (hj ((project_eq e _ _).mp hh)) hz

variable {v : Layout k E D}

theorem identity_depth (u : Lift e M x) {z : 𝓞 E} {a : v.Choices}
    (hz : v.Represents m a z) (he : M.val = Matrix.scalar _ (project e z)) :
    m^2 ∣ x-2 := by
  have hj : levelIdeal D m ≤ Ideal.span {m} :=
    Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left _ _)
  have h := u.depth he hj (Ideal.mem_span_singleton.mpr hz.one) (by simp)
  rwa [mul_one, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h

theorem sign_depth (u : Lift e M x) {z : 𝓞 E} {a : v.Choices}
    (hz : v.Represents m a z) (he : M.val = Matrix.scalar _ (project e z))
    (p : v.S) (g : E ≃ₐ[k] E) :
    component (v.plan p).orbit.reduction g x = if a (v.atBit p g) then -2 else 2 := by
  have hs : (signValue (a (v.atBit p g)):𝓞 E)^2 = 1 := by
    unfold signValue
    split <;> simp
  have ht := u.depth he (v.level_at m p g) (hz.sign p g) hs
  have hp := ((v.plan p).orbit.comp_zero g _).mpr ht
  rw [map_sub, sub_eq_zero, map_mul, map_ofNat] at hp
  rw [hp]
  unfold signValue
  split <;> simp

theorem signed_pairing (h : v.Fits m) (u : Lift e M x) (hs : M ∈ signs e h) :
    ∃ w : 𝓞 E, x-2 = m^2*w ∧ ∀ p : v.S,
      Nonempty (Pairing (v.plan p).orbit.reduction (v.child p) (v.parent p) w (D / p.val)) := by
  obtain ⟨a,z,hz,he⟩ := hs
  obtain ⟨w,hw⟩ := identity_depth u hz he
  exact ⟨w,hw,fun p => ⟨(v.plan p).pairing (h.local_fit p) (fun i => a ⟨p,i⟩)
    hw (sign_depth u hz he p)⟩⟩

end Layout
end Density
