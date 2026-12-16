import EveryGenus37.BoundsReal

/-! Elementary-order route. Prescribe only the active marks and two reserves
at the chosen stage. The seed rank varies with the number of active marks.
The interpolation interval, depths and retained signs are unchanged. -/
open Real
namespace EveryGenus37
open Bounds
noncomputable section

def ramp (t : ℝ) := (t - 28300000) / 28300000
def seedSize (t : ℝ) := ⌈2160 + 780 * ramp t⌉₊
def seedBits (t : ℝ) := 8 * seedSize t - 1304

theorem schedule {t : ℝ} (l : 28300000 ≤ t) (u : t ≤ 56600000) :
    2160 ≤ seedSize t ∧ seedSize t ≤ 2941 ∧ seedBits t ≤ 22366 ∧
    4*(22382 + (26 + (count t + 2))) ≤ (seedSize t - 3)^2 ∧
    89/40 * (seedBits t : ℝ) + 1500 + 605 - 999/4000 * kAff t +
      kappa*t ≤ -1000 := by
  have hl : 0 ≤ ramp t := by unfold ramp; linarith
  have hu : ramp t ≤ 1 := by unfold ramp; linarith
  have h₁ : 2160 + 780 * ramp t ≤ (seedSize t : ℝ) := Nat.le_ceil _
  have h₂ : (seedSize t : ℝ) < 2160 + 780 * ramp t + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have a : 2160 ≤ seedSize t := by exact_mod_cast (show (2160:ℝ) ≤ seedSize t by linarith)
  have b : seedSize t ≤ 2941 := by exact_mod_cast (show (seedSize t:ℝ) ≤ 2941 by linarith)
  have c : seedBits t ≤ 22366 := by unfold seedBits; omega
  have ha : kAff t = 1100000 + 997152*ramp t := by unfold kAff ramp; ring
  refine ⟨a,b,c,?_,?_⟩
  · have hc := (count_bounds l u).2.2.2
    have h : 4*((22382:ℝ) + (26 + ((count t : ℝ) + 2))) ≤
        ((seedSize t : ℝ) - 3)^2 := by
      linarith only [hc, ha, h₁, hl, sq_nonneg ((seedSize t : ℝ) - 3 - 2557)]
    have hx : ((seedSize t - 3 : ℕ) : ℝ) = (seedSize t : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [← hx] at h
    exact_mod_cast h
  · unfold seedBits kappa
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [ha]
    unfold ramp at *
    linarith only [h₂,l,u]

theorem order_slack {n : ℕ} {t A V ν₁ νe G : ℝ}
    (hn : 0 < n) (l : 28300000 ≤ t) (u : t ≤ 56600000)
    (v : V ≤ t + 201)
    (area : A ≤ 89/40 * (seedBits t : ℝ) + 1500 + 3 * V - (pairs n t : ℝ) / n)
    (base : ν₁ ≤ 27 * count t - 1700000)
    (depth : t + 200 - νe < (seedBits t : ℝ) + 47)
    (lcm : G ≤ A - (3 * νe - 2 * ν₁)) :
    A ≤ (3 - kappa) * t - 1000 ∧ G ≤ gcdGoal t := by
  obtain ⟨_,_,d,_,cap⟩ := schedule l u
  have hd : (seedBits t : ℝ) ≤ 22366 := by exact_mod_cast d
  have a := (pairs_bounds hn l u).1
  have b := (count_bounds l u).2.2.2
  have y := (margins l).2.1
  unfold gcdCap at y
  constructor
  · linarith only [cap,area,v,a]
  · linarith only [hd,a,b,y,v,area,base,depth,lcm]

end
end EveryGenus37
