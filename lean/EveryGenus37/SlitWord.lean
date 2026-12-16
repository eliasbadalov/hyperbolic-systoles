import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Tactic.Linarith

/-!
Reduction for finite words of relatively lifted paths on the two sides.
Words permit entire subpaths on a seam. There is no transversality
condition, and transferring such an arc costs exactly its boundary length.
The letters are actual homotopy classes in the target space.
-/

open Path.Homotopic
namespace EveryGenus37.Slit

variable {S Z : Type*} [TopologicalSpace Z]

abbrev Arrow (J : S → Z) (x y : S) := Path.Homotopic.Quotient (J x) (J y)
abbrev Edges (J : S → Z) := Bool → ∀ x y : S, Arrow J x y → ℝ → Prop

variable {J : S → Z} {E : Edges J} {x y z : S} {d e : ℝ} {n : ℕ} {b : Bool}

inductive Word (E : Edges J) : ℕ → ∀ x y : S, Arrow J x y → ℝ → Prop where
  | nil (x : S) : Word E 0 x x (Path.Homotopic.Quotient.refl (J x)) 0
  | cons {n : ℕ} {x y z : S} {f : Arrow J x y} {g : Arrow J y z}
      {d e : ℝ} {b : Bool} (head : E b x y f d) (tail : Word E n y z g e) :
      Word E (n+1) x z (f.trans g) (d+e)

theorem Word.single {f : Arrow J x y} (a : E b x y f d) : Word E 1 x y f d := by
  simpa using Word.cons a (Word.nil y)

theorem Word.snoc {f : Arrow J x y} {g : Arrow J y z}
    (u : Word E n x y f d) (v : E b y z g e) : Word E (n+1) x z (f.trans g) (d+e) := by
  induction u with
  | nil => simpa using Word.single v
  | cons a _ ih =>
    simpa only [Path.Homotopic.Quotient.trans_assoc,add_assoc] using Word.cons a (ih v)

def Nonnegative (E : Edges J) : Prop :=
  ∀ {b x y f d}, E b x y f d → 0 ≤ d

theorem Word.nonneg (hn : Nonnegative E) {f : Arrow J x y} (u : Word E n x y f d) : 0 ≤ d := by
  induction u with
  | nil => exact le_rfl
  | cons a _ ih => exact add_nonneg (hn a) ih

def Merge (E : Edges J) : Prop :=
  ∀ {b x y z f g d e}, E b x y f d → E b y z g e → E b x z (f.trans g) (d+e)

def Switch (E : Edges J) (L : ℝ) : Prop :=
  ∀ {b x y f d}, E b x y f d → d < L/4 → E (!b) x y f d

def Solo (E : Edges J) (L : ℝ) : Prop :=
  ∀ {b x f d}, E b x x f d → d < L → f = Path.Homotopic.Quotient.refl (J x)

def Couple (E : Edges J) (L : ℝ) : Prop :=
  ∀ {b x y f g d e}, E b x y f d → E (!b) y x g e → d + e < L →
    f.trans g = Path.Homotopic.Quotient.refl (J x)

def Contracts (E : Edges J) (L : ℝ) (n : ℕ) : Prop :=
  ∀ {x f d}, Word E n x x f d → d < L → f = Path.Homotopic.Quotient.refl (J x)

variable {L : ℝ}

private theorem irreducible (hm : Merge E) (hs : Switch E L)
    (ih : Contracts E L (n+1)) {c : Bool}
    {f : Arrow J x y} {g : Arrow J y z} {h : Arrow J z x} {k : ℝ}
    (a : E b x y f d) (a' : E c y z g e) (w : Word E n z x h k)
    (len : d + (e + k) < L)
    (ne : f.trans (g.trans h) ≠ Path.Homotopic.Quotient.refl (J x)) :
    b ≠ c ∧ L/4 ≤ d ∧ L/4 ≤ e := by
  have no (r : Bool) (hr : E r x z (f.trans g) (d+e)) : False :=
    ne (by rw [← Path.Homotopic.Quotient.trans_assoc]; exact ih (Word.cons hr w) (by linarith))
  have diff : b ≠ c := by rintro rfl; exact no _ (hm a a')
  have eq : (!b) = c := by cases b <;> cases c <;> first | rfl | contradiction
  refine ⟨diff, le_of_not_gt ?_, le_of_not_gt ?_⟩
  · intro hlt
    exact no _ (hm (hs a hlt) (eq.symm ▸ a'))
  · intro hlt
    have ee : (!c) = b := by rw [← eq,Bool.not_not]
    exact no _ (hm a (ee ▸ hs a' hlt))

private theorem rotate {f : Arrow J x y} {g : Arrow J y x}
    (ne : f.trans g ≠ Path.Homotopic.Quotient.refl (J x)) :
    g.trans f ≠ Path.Homotopic.Quotient.refl (J y) := by
  intro h
  have he : g = f.symm := by
    calc
      g = g.trans (f.trans f.symm) := by simp
      _ = (g.trans f).trans f.symm := (Path.Homotopic.Quotient.trans_assoc ..).symm
      _ = _ := by rw [h]; simp
  exact ne (by rw [he]; simp)

private theorem pair (hm : Merge E) (ho : Solo E L) (hp : Couple E L)
    {c : Bool} {f : Arrow J x y} {g : Arrow J y x}
    (a : E b x y f d) (a' : E c y x g e) (len : d + e < L) :
    f.trans g = Path.Homotopic.Quotient.refl (J x) := by
  by_cases h : b = c
  · subst c; exact ho (hm a a') len
  have h' : c = (!b) := by cases b <;> cases c <;> first | rfl | contradiction
  subst c
  exact hp a a' len

private theorem triple (hm : Merge E) (hs : Switch E L)
    (ih : Contracts E L 2) {c r : Bool}
    {f : Arrow J x y} {g : Arrow J y z} {h : Arrow J z x} {k : ℝ}
    (a : E b x y f d) (a' : E c y z g e) (a'' : E r z x h k)
    (len : d + (e + k) < L) :
    f.trans (g.trans h) = Path.Homotopic.Quotient.refl (J x) := by
  by_contra ne
  have bc := (irreducible hm hs ih a a' (Word.single a'') len ne).1
  have ne' := rotate ne
  rw [Path.Homotopic.Quotient.trans_assoc] at ne'
  have cr := (irreducible hm hs ih a' a'' (Word.single a) (by linarith) ne').1
  have ne'' := rotate ne'
  rw [Path.Homotopic.Quotient.trans_assoc] at ne''
  have rb := (irreducible hm hs ih a'' a (Word.single a') (by linarith) ne'').1
  cases b <;> cases c <;> cases r <;> contradiction

private theorem four (hn : Nonnegative E) (hm : Merge E) (hs : Switch E L)
    (ih : Contracts E L (n+3)) {u v : S} {c r s : Bool}
    {f : Arrow J x y} {g : Arrow J y z} {h : Arrow J z u} {j : Arrow J u v}
    {p : Arrow J v x} {k m l : ℝ}
    (a : E b x y f d) (a' : E c y z g e) (a'' : E r z u h k) (a''' : E s u v j m)
    (w : Word E n v x p l) (len : d + (e + (k + (m+l))) < L) :
    f.trans (g.trans (h.trans (j.trans p))) = Path.Homotopic.Quotient.refl (J x) := by
  by_contra ne
  have ⟨_,h1,h2⟩ := irreducible hm hs ih a a' (Word.cons a'' (Word.cons a''' w)) len ne
  rw [← Path.Homotopic.Quotient.trans_assoc] at ne
  have ne' := rotate ne
  have w' := (w.snoc a).snoc a'
  have ne'' : h.trans (j.trans ((p.trans f).trans g)) ≠
      Path.Homotopic.Quotient.refl (J z) := by
    simpa only [Path.Homotopic.Quotient.trans_assoc] using ne'
  have ⟨_,h3,h4⟩ := irreducible hm hs ih a'' a''' w' (by linarith) ne''
  linarith [w.nonneg hn]

theorem contracts (hn : Nonnegative E) (hm : Merge E) (hs : Switch E L)
    (ho : Solo E L) (hp : Couple E L) (n : ℕ) : Contracts E L n := by
  induction n with
  | zero =>
    intro x f d w _
    cases w
    rfl
  | succ n ih =>
    intro x f d w len
    cases w with
    | cons a tail =>
      cases tail with
      | nil =>
        rw [add_zero] at len
        rw [Path.Homotopic.Quotient.trans_refl]
        exact ho a len
      | cons a' tail' =>
        cases tail' with
        | nil =>
          rw [add_zero] at len
          rw [Path.Homotopic.Quotient.trans_refl]
          exact pair (E := E) hm ho hp a a' len
        | cons a'' tail'' =>
          cases tail'' with
          | nil =>
            rw [add_zero] at len
            rw [Path.Homotopic.Quotient.trans_refl]
            exact triple hm hs ih a a' a'' len
          | cons a''' tail''' => exact four hn hm hs ih a a' a'' a''' tail''' len

end EveryGenus37.Slit

