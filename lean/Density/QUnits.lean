import Density.QSplit

noncomputable section
open Matrix
open scoped MatrixGroups
namespace Density.Quat

variable {R S : Type} [CommRing R] [CommRing S] {a b : R}

abbrev Ones (a b : R) := ↥(unitary (Q a b))

theorem norm_one (x : Ones a b) : nrd x.val = 1 := by
  rw [nrd, Unitary.mul_star_self_of_mem x.property]
  rfl

theorem mem_ones {x : Q a b} (h : nrd x = 1) : x ∈ unitary (Q a b) :=
  ⟨by rw [conj_mul,h,map_one],by rw [mul_conj,h,map_one]⟩

def coeff (f : R →+* S) (a b : R) : Ones a b →* Q (f a) (f b) :=
  (changeRing f a b).toMonoidHom.comp (unitary (Q a b)).subtype

theorem coeff_norm (f : R →+* S) (x : Ones a b) : nrd (coeff f a b x) = 1 := by
  change nrd (changeRing f a b x.val) = 1
  rw [nrd_change,norm_one,map_one]

def intoUnits (f : R →+* S) (a b : R) : Ones a b →* (Q (f a) (f b))ˣ :=
  (Units.map (changeRing f a b).toMonoidHom).comp Unitary.toUnits

theorem into_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (intoUnits f a b) :=
  fun _ _ he => Subtype.ext (change_injective hf (congrArg Units.val he))

def rep (f : R →+* S) {u v : S} (h : u^2 - f a*v^2 = f b) : Ones a b →* SL(2,S) :=
  normOneMap (coeff f a b) (coeff_norm f) h

theorem rep_trace (f : R →+* S) {u v : S} (h : u^2 - f a*v^2 = f b) (x : Ones a b) :
    Matrix.trace (rep f h x).val = f (2*x.val.re) := by
  change Matrix.trace (mat h (coeff f a b x)) = _
  rw [mat_trace, map_mul, map_ofNat]
  rfl

def minus (a b : R) : Ones a b := ⟨-1,mem_ones (by simp [nrd_eq])⟩

theorem rep_minus (f : R →+* S) {u v : S} (h : u^2 - f a*v^2 = f b) :
    rep f h (minus a b) = -1 := by
  apply Subtype.ext
  change mat h (changeRing f a b (-1)) = -(1 : Matrix (Fin 2) (Fin 2) S)
  rw [map_neg, map_one, map_neg, map_one]

end Density.Quat
