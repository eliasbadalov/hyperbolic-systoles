import EveryGenus37.TraceQuatCircle
import EveryGenus37.TraceQuatSplit
import EveryGenus37.TraceQuatPower
import EveryGenus37.TraceRatios

/-! Deletion ratios for the explicit order, including primes dividing b. -/

namespace EveryGenus37.Trace

open NumberField Density.Quat Finset
open scoped Classical
attribute [local instance] integersInfinite
set_option exponentiation.threshold 400

variable {F : Type} [Field F] [NumberField F] (P : Ideal (𝓞 F)) [P.IsMaximal]
    (h₂ : (2 : 𝓞 F) ∉ P) (b : 𝓞 F)

include h₂

omit [NumberField F] [P.IsMaximal] in
private theorem residue_odd : (2 : (𝓞 F) ⧸ P) ≠ 0 := by
  rw [← map_ofNat (Ideal.Quotient.mk P) 2]
  exact Ideal.Quotient.eq_zero_iff_mem.not.mpr h₂

theorem orderCard_split (hb : b ∉ P) (m : ℕ) :
    orderCard P b (m + 1) = slot (Ideal.absNorm P) (m + 1) := by
  let := Ideal.Quotient.field P
  have hz := Ideal.Quotient.eq_zero_iff_mem.not.mpr hb
  have hQ : Nat.card ((𝓞 F) ⧸ P) = Ideal.absNorm P := rfl
  rw [orderCard_formula P h₂, split_card (residue_odd P h₂) hz,
    hQ, slot, pow_succ (Ideal.absNorm P) (3 * m), mul_assoc]

theorem orderCard_flat (hb : b ∈ P) (m : ℕ) :
    orderCard P b (m + 1) = Ideal.absNorm P ^ (3 * m + 2) * (Ideal.absNorm P - 1) ∨
    orderCard P b (m + 1) = Ideal.absNorm P ^ (3 * m + 2) * (Ideal.absNorm P + 1) := by
  let := Ideal.Quotient.field P
  have hQ : Nat.card ((𝓞 F) ⧸ P) = Ideal.absNorm P := rfl
  rw [orderCard_formula P h₂, Ideal.Quotient.eq_zero_iff_mem.mpr hb, pow_add]
  rcases flat_card _ (residue_odd P h₂) with e | e
  · left; rw [e, hQ, mul_assoc]
  · right; rw [e, hQ, mul_assoc]

/-- Only primes dividing b need an upper correction, and even there it
is at most the factor (Q+1)/Q, once per distinct prime. -/
theorem orderCard_upper (m : ℕ) :
    orderCard P b (m + 1) * Ideal.absNorm P ≤
      Ideal.absNorm P ^ (3 * (m + 1)) * (Ideal.absNorm P + if b ∈ P then 1 else 0) := by
  by_cases h : b ∈ P
  · rw [ite_eq_left h]
    rcases orderCard_flat P h₂ b h m with he | he
    · rw [he, mul_right_comm, ← pow_succ, show 3 * m + 2 + 1 = 3 * (m + 1) by omega]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [he, mul_right_comm, ← pow_succ, show 3 * m + 2 + 1 = 3 * (m + 1) by omega]
  · rw [ite_eq_right h, add_zero, orderCard_split P h₂ b h, slot]
    apply Nat.mul_le_mul_right
    refine (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans ?_
    rw [← pow_add, show 3 * m + 1 + 2 = 3 * (m + 1) by omega]

theorem orderCard_deepen (m e : ℕ) :
    orderCard P b (m + 1 + e) = orderCard P b (m + 1) * Ideal.absNorm P ^ (3 * e) := by
  rw [show m + 1 + e = m + e + 1 by omega, orderCard_formula P h₂,
    orderCard_formula P h₂, mul_add, pow_add]
  ring

theorem order_slot_ratio {p e : ℕ} (hQ : Ideal.absNorm P = p ^ 2) (hp : p < 2 ^ 27)
    (he : 1 ≤ e) (he' : e ≤ 2) (v : ℕ) :
    ∃ u, orderCard P b (v + e) = orderCard P b v * u ∧
      p ^ (6 * e - 4) ∣ u ∧ u ≤ 2 ^ 324 := by
  cases v with
  | succ v =>
    refine ⟨deletion p e (v + 1), ?_, deletion_primary _ _ _, deletion_upper hp.le he he' _⟩
    rw [orderCard_deepen P h₂, hQ, ← pow_mul, deletion, ite_eq_right (Nat.succ_ne_zero v),
      show 2 * (3 * e) = 6 * e by omega]
  | zero =>
    by_cases hb : b ∈ P
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
      have hcard : ∃ c, orderCard P b (m + 1) = p ^ (6 * (m + 1) - 2) * c ∧
          c ≤ (2 ^ 27) ^ 2 := by
        have hc : p ^ 2 + 1 ≤ (2 ^ 27) ^ 2 :=
          Nat.succ_le_of_lt (Nat.pow_lt_pow_left hp (by decide))
        have h := orderCard_flat P h₂ b hb m
        rw [hQ, ← pow_mul, show 2 * (3 * m + 2) = 6 * (m + 1) - 2 by omega] at h
        rcases h with e | e
        · exact ⟨_, e, by omega⟩
        · exact ⟨_, e, hc⟩
      obtain ⟨c, hval, hc⟩ := hcard
      refine ⟨p ^ (6 * (m + 1) - 2) * c,
        by rw [zero_add, orderCard_zero, one_mul]; exact hval, ?_, ?_⟩
      · exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
      · refine (Nat.mul_le_mul (Nat.pow_le_pow_left hp.le _) hc).trans ?_
        rw [← pow_add, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
    · refine ⟨deletion p e 0, ?_, deletion_primary _ _ _, deletion_upper hp.le he he' _⟩
      rw [orderCard_zero]
      have hl : orderCard P b e = slot (p ^ 2) e := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
        rw [orderCard_split P h₂ b hb, hQ]
      rw [zero_add, hl]
      simpa only [zero_add, slot] using slot_delete he p 0

omit h₂ in
theorem order_row_ratio {ι : Type*} [Fintype ι] {n p e : ℕ} (hn : n = 2 * Fintype.card ι)
    (Q : ι → Ideal (𝓞 F)) [∀ i, (Q i).IsMaximal] (ho : ∀ i, (2 : 𝓞 F) ∉ Q i)
    (hQ : ∀ i, Ideal.absNorm (Q i) = p ^ 2) (hp : p < 2 ^ 27)
    (he : 1 ≤ e) (he' : e ≤ 2) (v : ι → ℕ) :
    ∃ U, (∏ i, orderCard (Q i) b (v i + e)) = (∏ i, orderCard (Q i) b (v i)) * U ∧
      p ^ (n * (3 * e - 2)) ∣ U ∧ U ≤ 2 ^ (162 * n) := by
  choose u hu hdiv hle using (fun i =>
    order_slot_ratio (Q i) (ho i) b (hQ i) hp he he' (v i))
  refine ⟨∏ i, u i, by simp_rw [hu, prod_mul_distrib], ?_, ?_⟩
  · have h := prod_dvd_prod_of_dvd (s := univ) (fun _ => p ^ (6 * e - 4)) u
      (fun i _ => hdiv i)
    rw [prod_const, card_univ, ← pow_mul, show 6 * e - 4 = 2 * (3 * e - 2) by omega,
      show 2 * (3 * e - 2) * Fintype.card ι = n * (3 * e - 2) by rw [hn]; ring] at h
    exact h
  · have h := prod_le_prod₀ (s := univ) (f := u) (g := fun _ => 2 ^ 324)
      (fun _ _ => Nat.zero_le _) (fun i _ => hle i)
    rw [prod_const, card_univ, ← pow_mul,
      show 324 * Fintype.card ι = 162 * n by rw [hn]; ring] at h
    exact h

end EveryGenus37.Trace
