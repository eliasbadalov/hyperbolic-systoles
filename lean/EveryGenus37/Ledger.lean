import EveryGenus37.Radix
import Mathlib.Data.Nat.GCD.Basic

namespace EveryGenus37

open Finset

def common {k : ℕ} (A : ℕ) (B : Fin k → ℕ) := A.gcd (univ.gcd B)

theorem common_spec {k A d : ℕ} {B : Fin k → ℕ} :
    d ∣ common A B ↔ d ∣ A ∧ ∀ i, d ∣ B i := by
  constructor
  · intro hd
    exact ⟨hd.trans (Nat.gcd_dvd_left _ _),fun i =>
      (hd.trans (Nat.gcd_dvd_right _ _)).trans (Finset.gcd_dvd (mem_univ i))⟩
  rintro ⟨hd,hb⟩
  exact Nat.dvd_gcd hd (Finset.dvd_gcd fun i _ => hb i)

/-- Deletion ratios need not be coprime. Their lcm is the order
of the subgroup they induce via the shifted genera modulo A. -/
theorem common_lcm {k A : ℕ} {B U : Fin k → ℕ}
    (ha : 0 < A) (factor : ∀ i, B i * U i = A) :
    common A B * univ.lcm U = A := by
  let h := common A B
  let l := univ.lcm U
  have hl : l ∣ A := Finset.lcm_dvd fun i _ => ⟨B i,by rw [mul_comm,factor i]⟩
  have hp := Nat.pos_of_dvd_of_pos hl ha
  have hh : h ∣ A ∧ ∀ i, h ∣ B i := common_spec.mp (dvd_refl _)
  have hlh : l ∣ A/h := by
    refine Finset.lcm_dvd fun i _ => (Nat.dvd_div_iff_mul_dvd hh.1).mpr ?_
    rw [← factor i]
    exact Nat.mul_dvd_mul (hh.2 i) (dvd_refl _)
  have hdiv : A/l ∣ h := by
    refine common_spec.mpr ⟨Nat.div_dvd_of_dvd hl,fun i => ?_⟩
    apply (Nat.div_dvd_iff_dvd_mul hl hp).mpr
    have hi : U i ∣ l := Finset.dvd_lcm (mem_univ i)
    calc
      A = U i * B i := by rw [mul_comm,factor i]
      _ ∣ l * B i := Nat.mul_dvd_mul hi (dvd_refl _)
  apply Nat.dvd_antisymm
  · exact Nat.mul_dvd_of_dvd_div hh.1 hlh
  · calc
      A = A/l*l := (Nat.div_mul_cancel hl).symm
      _ ∣ h*l := Nat.mul_dvd_mul hdiv (dvd_refl _)

/-- All terms are full genera. The r extra handles come from r+1
parallel slits on the anchor pair. The ancillary terms each use one slit.
The lower bound on both anchor sizes is uniform, even for k=0. -/
theorem allocation {k g A : ℕ} (B U : Fin k → ℕ) (ha : 0 < A)
    (factor : ∀ i, B i * U i = A)
    (budget : 4 * ((k+2)*A + k+2) ≤ g) :
    ∃ (d : Fin k → ℕ) (a b r : ℕ),
      r = (g-k-2) % common A B ∧ r < common A B ∧
      (∀ i, 0 < d i ∧ d i ≤ U i) ∧
      (∑ i, d i * B i) ≤ k*A ∧
      0 < a ∧ a ≤ b ∧ b ≤ a+1 ∧ g ≤ 4*(a*A) ∧ g ≤ 4*(b*A) ∧
      g = (a*A+1) + (b*A+1) + r + ∑ i, (d i * B i + 1) := by
  let h := common A B
  have hp : 0 < h := Nat.gcd_pos_of_pos_left _ ha
  have hh : h ≤ A := Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)
  let r := (g-k-2) % h
  let x := g-k-2-r
  have hr : r < h := Nat.mod_lt _ hp
  have hx : h ∣ x := by
    refine ⟨(g-k-2)/h,?_⟩
    have he := Nat.mod_add_div (g-k-2) h
    unfold x r
    omega
  rw [Nat.add_mul, two_mul] at budget
  have hbudget : k*A ≤ x := by unfold x; omega
  have hcomp (m : ℕ) (hm : m ∣ A) (hb : ∀ i, m ∣ B i) : m ∣ x :=
    (common_spec.mpr ⟨hm,hb⟩).trans hx
  obtain ⟨d,hd,hs,N,hN⟩ := backward B U ha (dvd_refl _) ha factor hbudget hcomp
  let a := N/2
  let b := N-a
  have eq : a+b=N := by unfold b a; omega
  have hab : a ≤ b := by unfold b a; omega
  have hab' : b ≤ a+1 := by unfold b a; omega
  have hba : b*A ≤ a*A+A := by
    simpa only [Nat.add_mul,one_mul] using Nat.mul_le_mul_right A hab'
  have he : g = k+2+r+(∑ i, d i * B i)+a*A+b*A := by
    rw [add_assoc _ (a*A),← Nat.add_mul,eq,mul_comm N A]
    unfold x at hN
    omega
  have hga : g ≤ 4*(a*A) := by omega
  have hgb : g ≤ 4*(b*A) := hga.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hab))
  have hap : 0 < a := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at hga; omega)
  refine ⟨d,a,b,r,rfl,hr,hd,hs,hap,hab,hab',hga,hgb,?_⟩
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

end EveryGenus37
