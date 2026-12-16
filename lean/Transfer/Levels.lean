import Transfer.Layer
import Density.Stages

noncomputable section
open Density.Quat NumberField Module
open scoped NumberField
namespace Transfer.Congruence

variable {R : Type} [CommRing R] [IsDomain R] {a b t p : R}

theorem powers_dvd (H : Subgroup (Ones a b)) (ht : t ≠ 0) (hp : p ∣ t)
    (ho : IsCoprime p 2) (hh : H ≤ principal a b t) (i : ℕ) :
    (principal a b (t*p^i)).relIndex H ∣ ((Nat.card (Residue p))^3)^i := by
  induction i with
  | zero =>
    rw [pow_zero,pow_zero,mul_one,Subgroup.relIndex_eq_one.mpr hh]
  | succ i ih =>
    let K := H ⊓ principal a b (t*p^i)
    have hne : p ≠ 0 := ne_zero_of_dvd_ne_zero ht hp
    have h := step_dvd K (mul_ne_zero ht (pow_ne_zero i hne)) (dvd_mul_of_dvd_left hp _)
      ho inf_le_right
    rw [pow_succ,← mul_assoc,pow_succ,mul_comm _ ((Nat.card (Residue p))^3)]
    rw [show (principal a b (t*p^i*p)).relIndex H =
        (principal a b (t*p^i*p)).relIndex K * (principal a b (t*p^i)).relIndex H by
      unfold K
      rw [inf_comm H, Subgroup.relIndex_inf_mul_relIndex,
        inf_of_le_left (anti (dvd_mul_right _ _))]]
    exact mul_dvd_mul h ih

theorem two_powers_dvd (H : Subgroup (Ones a b)) (ht : t ≠ 0)
    (hp : p ∣ t) (ho : IsCoprime p 2) (hh : H ≤ principal a b t)
    {q : R} (hq : q ∣ t) (ho' : IsCoprime q 2) (i j : ℕ) :
    (principal a b (t*p^i*q^j)).relIndex H ∣
      ((Nat.card (Residue p))^3)^i * ((Nat.card (Residue q))^3)^j := by
  have hne := ne_zero_of_dvd_ne_zero ht hp
  have h := powers_dvd (principal a b (t*p^i) ⊓ H)
    (mul_ne_zero ht (pow_ne_zero i hne)) (dvd_mul_of_dvd_left hq _) ho' inf_le_left j
  have he := mul_dvd_mul h (powers_dvd H ht hp ho hh i)
  rw [Subgroup.relIndex_inf_mul_relIndex,inf_of_le_left (anti (dvd_mul_right _ _)),
    mul_comm _ (((Nat.card (Residue p))^3)^i)] at he
  exact he

variable {E : Type} [Field E] [NumberField E]

theorem residue_size (E : Type) [Field E] [NumberField E] (p : ℕ) :
    (Nat.card (Residue (p : 𝓞 E)))^3 = p^(3 * finrank ℚ E) := by
  change (Ideal.absNorm (Ideal.span {(p:𝓞 E)}))^3 = _
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,← pow_mul,mul_comm]

theorem integer_levels {a b : 𝓞 E} (H : Subgroup (Ones a b))
    (hh : H ≤ principal a b 15) (i j : ℕ) :
    (principal a b (15*3^i*5^j)).relIndex H ∣
      (3^(3 * finrank ℚ E))^i * (5^(3 * finrank ℚ E))^j := by
  rw [← residue_size E 3,← residue_size E 5]
  push_cast
  exact two_powers_dvd H (by norm_num) ⟨5,by norm_num⟩ ⟨1,-1,by ring⟩ hh
    ⟨3,by norm_num⟩ ⟨1,-2,by ring⟩ i j

end Transfer.Congruence
