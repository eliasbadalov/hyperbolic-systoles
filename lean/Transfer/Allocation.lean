import Transfer.Radix

namespace Transfer

/-- In each of k rows reserve P slots. A plain slot uses a single
surface of genus H+1. A doubled slot joins two copies along D circles,
adding D-1 handles and producing genus 2H+D+1. -/
theorem slot_sum {P k H : ℕ} (b : Fin k → ℕ) (hb : ∀ i, b i < P) :
    (∑ i, (b i * (2*H + P^i.val + 1) + (P-b i) * (H+1))) =
    k*P + (∑ i, b i * P^i.val) + H * (∑ i, (P + b i)) := by
  have e (i : Fin k) : b i * (2*H + P^i.val + 1) + (P-b i) * (H+1) =
      P + b i * P^i.val + H * (P + b i) := by
    have h := congrArg (fun x : ℕ => x * (H+1)) (Nat.sub_add_cancel (hb i).le)
    calc
      _ = b i * (H + P^i.val) + (P-b i + b i) * (H+1) := by ring
      _ = _ := by rw [h]; ring
  rw [Finset.mul_sum]
  simp only [e, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact integer allocation, including every +1 in genus versus
genus minus one. B is the common factor of the native cover degrees.
The width of each row is P, independent of the potentially much larger B. -/
theorem allocate {P B M m k g : ℕ} (hP : 0 < P) (hB : 0 < B) (hc : B ≤ P^k)
    (u : Fin (m+1) → ℕ) (hlast : u (Fin.last m) = 1)
    (hu : ∀ i, Nat.Coprime (u i) P)
    (hg : m+1 + k*P + B * (2 * P * (∑ i, P^i.val * u i) + M * (k * (2*P))) ≤ g) :
    ∃ (a : Fin (m+1) → ℕ) (b : Fin k → ℕ), (∀ i, 0 < a i) ∧ (∀ i, b i < P) ∧
      g = (∑ i, (a i * (B * (P^i.val * u i)) + 1)) +
        ∑ i, (b i * (2*(B*M) + P^i.val + 1) + (P-b i)*(B*M+1)) := by
  let N := m+1+k*P
  let x := (g-N)/B
  let z := (g-N)%B
  have hx : 2*P * (∑ i, P^i.val * u i) + M * (k*(2*P)) ≤ x := by
    unfold x
    rw [Nat.le_div_iff_mul_le hB, mul_comm]
    unfold N
    omega
  have hgz : g = N + z + B*x := by
    have h := Nat.mod_add_div (g-N) B
    unfold x z
    unfold N at *
    omega
  obtain ⟨b,hb,hz⟩ := handle_digits hP k z ((Nat.mod_lt _ hB).trans_le hc)
  let c := ∑ i, (P + b i)
  have hcb : c ≤ k*(2*P) := by
    calc
      _ ≤ ∑ _i : Fin k, 2*P := Finset.sum_le_sum fun i _ => by have := hb i; omega
      _ = _ := by simp
  have hmc := Nat.mul_le_mul_left M hcb
  obtain ⟨a,ha,he⟩ := ladder hP m u hlast hu (x - M*c) (by omega)
  have hxe : x = (∑ i, a i * (P^i.val * u i)) + M*c := by omega
  refine ⟨a,b,ha,hb,?_⟩
  rw [slot_sum b hb, hgz, hz, hxe, Finset.sum_add_distrib]
  have e (i : Fin (m+1)) : a i * (B * (P^i.val * u i)) = B * (a i * (P^i.val * u i)) := by ring
  simp only [e, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  unfold N c
  ring

end Transfer
