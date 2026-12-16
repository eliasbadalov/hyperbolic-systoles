import Density.Descent
import Mathlib.GroupTheory.OrderOfElement

namespace Density.Descent

variable {G A : Type} [Group G] [CommGroup A] [MulDistribMulAction G A]

def Preserves (v : A → ℤ) (g : G) : Prop := ∀ x, v (g • x) = v x

def LocallySplit (v : A → ℤ) (f : G → G → A) : Prop :=
  ∃ w : G → ℤ, ∀ g h, Preserves v g → Preserves v h → v (f g h) = w g + w h - w (g*h)

variable {v : A → ℤ} {f : G → G → A}

theorem Preserves.mul {g h : G} (hg : Preserves v g) (hh : Preserves v h) :
    Preserves v (g*h) := fun x => by rw [mul_smul,hg,hh]

theorem Preserves.pow {g : G} (hg : Preserves v g) (n : ℕ) : Preserves v (g^n) := by
  induction n with
  | zero => intro x; rw [pow_zero,one_smul]
  | succ n ih => rw [pow_succ]; exact ih.mul hg

theorem LocallySplit.adjusted (hl : LocallySplit v f) (hv : ∀ x y, v (x*y) = v x + v y)
    (c : G → A) : LocallySplit v (adjust f c) := by
  obtain ⟨w,hw⟩ := hl
  have hd (x y : A) : v (x/y) = v x - v y := by
    rw [eq_sub_iff_add_eq,← hv,div_mul_cancel]
  refine ⟨fun g => w g - v (c g),fun g h hg hh => ?_⟩
  dsimp only
  rw [adjust,hd,cob,hd,hv,hg,hw _ _ hg hh]
  omega

theorem even_of_inflated [Finite G] {H : Subgroup G} (hi : H.index = 2)
    {a : A} (ha : Inflated H f a) (hl : LocallySplit v f) (hv : v 1 = 0)
    {g : G} (hg : g ∉ H) (hp : Preserves v g) : Even (v a) := by
  obtain ⟨w,hw⟩ := hl
  have hzero (h : G) (hh : h ∈ H) (hq : Preserves v h) : w h = 0 := by
    have h1 : w 1 = 0 := by
      have hpres : Preserves v (1:G) := by intro x; rw [one_smul]
      have he := hw 1 1 hpres hpres
      rw [ha.inside _ _ (.inl H.one_mem),hv,one_mul] at he
      omega
    have hpw (n : ℕ) : w (h^n) = n * w h := by
      induction n with
      | zero => simp [h1]
      | succ n ih =>
        have he := hw (h^n) h (hq.pow n) hq
        rw [ha.inside _ _ (.inr hh),hv] at he
        rw [pow_succ,Nat.cast_succ,add_mul,one_mul,← ih]
        omega
    have he := hpw (orderOf h)
    rw [pow_orderOf_eq_one,h1] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast (orderOf_pos h).ne')
  have he := hw g g hp hp
  rw [ha.outside _ _ hg hg,hzero _ (Subgroup.mul_self_mem_of_index_two hi g) (hp.mul hp),
    sub_zero] at he
  exact ⟨w g,he⟩

end Density.Descent
