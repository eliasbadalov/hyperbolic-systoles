import Density.Depth

open NumberField Matrix
open scoped NumberField MatrixGroups
noncomputable section
namespace Density

def dropSquare {R : Type} [CommRing R] (I : Ideal R) : SL(2,R ⧸ I^2) →* SL(2,R ⧸ I) :=
  SpecialLinearGroup.map (Ideal.Quotient.factor (by rw [pow_two]; exact Ideal.mul_le_left))

variable {E : Type} [Field E] {D : ℕ} {m x : 𝓞 E}

theorem square_lift (B : SL(2,𝓞 E ⧸ (levelIdeal D m)^2))
    (ht : Ideal.Quotient.mk _ x = Matrix.trace B.val) :
    Nonempty (Layout.Lift (RingEquiv.refl _) (dropSquare (levelIdeal D m) B) x) := by
  let I := levelIdeal D m
  choose a ha using fun i j => Ideal.Quotient.mk_surjective (I := I^2) (B i j)
  refine ⟨a 0 0,a 0 1,a 1 0,a 1 1,?_,?_,?_⟩
  · let f : (𝓞 E ⧸ I^2) →+* (𝓞 E ⧸ I) :=
      Ideal.Quotient.factor (by rw [pow_two]; exact Ideal.mul_le_left)
    have h (i j : Fin 2) : Ideal.Quotient.mk I (a i j) = f (B i j) := by
      rw [← ha i j]
      rfl
    ext i j
    fin_cases i <;> fin_cases j <;> exact h _ _
  · apply Ideal.Quotient.eq.mp
    rw [map_add, ha, ha, ht, Matrix.trace_fin_two]
  · apply Ideal.Quotient.eq.mp
    rw [map_sub,map_mul,map_mul,map_one,ha,ha,ha,ha]
    exact (Matrix.det_fin_two B.val).symm.trans B.det_coe

end Density
