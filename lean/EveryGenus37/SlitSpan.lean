import EveryGenus37.SlitCycles

/-!
A word of arbitrary side paths can be shortened to a path between
seams, together with at most one initial and one terminal step.
The two exterior steps of a loop either meet at a seam or combine on
one side. This avoids any hypothesis about transverse crossings.
-/

open Path.Homotopic
namespace EveryGenus37.Slit

variable {S Z : Type*} [TopologicalSpace Z] {J : S → Z}
  {E : Edges (@id Z)} {A : Edges J} {L : ℝ}

def Junctions (J : S → Z) (E : Edges (@id Z)) : Prop :=
  ∀ {b c x y z f g d e}, E b x y f d → E c y z g e → b ≠ c → y ∈ Set.range J

def Restriction (E : Edges (@id Z)) (A : Edges J) : Prop :=
  ∀ {b x y f d}, E b (J x) (J y) f d → A b x y f d

inductive Span (E : Edges (@id Z)) (A : Edges J) :
    ∀ x y : Z, Path.Homotopic.Quotient x y → ℝ → Prop where
  | single {b x y f d} (a : E b x y f d) : Span E A x y f d
  | outer {b c n x y i j f g h d e k}
      (a : E b x (J i) f d) (w : Word A n i j g e) (a' : E c (J j) y h k) :
      Span E A x y (f.trans (g.trans h)) (d+(e+k))

private theorem Span.prepend (hm : Merge E) (hj : Junctions J E) (hr : Restriction E A)
    {b x y z f g d e} (a : E b x y f d) (u : Span E A y z g e) :
    Span E A x z (f.trans g) (d+e) := by
  cases u with
  | @single c _ _ _ _ a' =>
    by_cases he : b = c
    · subst c; exact .single (hm a a')
    obtain ⟨i,rfl⟩ := hj a a' he
    simpa using (Span.outer a (Word.nil (E := A) i) a')
  | @outer c _ _ _ _ _ _ _ _ _ _ _ _ a' w a'' =>
    by_cases he : b = c
    · subst c
      simpa only [Path.Homotopic.Quotient.trans_assoc,add_assoc] using Span.outer (hm a a') w a''
    obtain ⟨i,rfl⟩ := hj a a' he
    simpa only [Path.Homotopic.Quotient.trans_assoc,add_assoc] using
      Span.outer a (Word.cons (hr (x := i) a') w) a''

theorem normalize_word (hm : Merge E) (hj : Junctions J E) (hr : Restriction E A)
    {n x y f d} (w : Word E n x y f d) : 0 < n → Span E A x y f d := by
  induction w with
  | nil => simp
  | @cons n _ _ _ _ _ _ _ _ a tail ih =>
    intro _
    cases n with
    | zero =>
      cases tail
      simpa using (Span.single (A := A) a)
    | succ n => exact Span.prepend hm hj hr a (ih (Nat.succ_pos n))

private theorem span_null (hm : Merge E) (hj : Junctions J E) (hr : Restriction E A)
    (ho : Solo E L) (ha : ∀ n, Contracts A L n) {x f d}
    (w : Span E A x x f d) (len : d < L) :
    f = Path.Homotopic.Quotient.refl x := by
  cases w with
  | single a => exact ho a len
  | @outer b c _ _ _ i j _ _ _ _ _ _ a mid a' =>
    by_cases he : c = b
    · subst c
      have endcap := hr (x := j) (y := i) (hm a' a)
      have h := ha _ (mid.snoc endcap) (by linarith)
      apply flip_trivial
      rw [Path.Homotopic.Quotient.trans_assoc]
      exact h
    obtain ⟨s,rfl⟩ := hj a' a he
    have h := Word.cons (hr (x := s) (y := i) a) (mid.snoc (hr (x := j) (y := s) a'))
    exact ha _ h len

theorem contracts_of_junctions (hm : Merge E) (hj : Junctions J E) (hr : Restriction E A)
    (ho : Solo E L) (ha : ∀ n, Contracts A L n) (n : ℕ) : Contracts E L n := by
  intro x f d w len
  cases n with
  | zero => cases w; rfl
  | succ n => exact span_null hm hj hr ho ha (normalize_word hm hj hr w (Nat.succ_pos n)) len

end EveryGenus37.Slit

