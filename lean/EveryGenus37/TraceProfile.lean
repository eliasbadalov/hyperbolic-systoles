import EveryGenus37.TraceOrder

/-! A simultaneous signed level gives all three trace inputs, including
zero depths and rows with positive underlying valuation. -/

namespace EveryGenus37.Trace

open Density.Quat Finset
open scoped Classical

variable {S : Type} [CommRing S] {A ι J κ : Type*} [CommRing A]
  {b M : S} {Q : ι → Ideal S} {v e : ι → ℕ} {label : ι → Option J}
  {x : Ones (-1 : S) b}

theorem order_detector (hx : x ∈ orderLevel (fun i => Q i ^ (v i + e i)) b label)
    (i : ι) (hli : label i = none) (δ : S →+* A)
    (hk : (Q i ^ (v i + e i)) ^ 2 ≤ RingHom.ker δ) : δ (2 * x.val.re) = 2 := by
  obtain ⟨s, hs⟩ := order_signs _ label hx
  have h := hs i
  rw [ite_eq_right (by simp [hli])] at h
  have hi := RingHom.mem_ker.mp (hk h)
  rwa [map_sub, map_ofNat, sub_eq_zero] at hi

variable [Fintype ι]
  (hQ : Pairwise (fun i j => IsCoprime (Q i) (Q j)))
  (hM : Ideal.span {M} = ∏ i, Q i ^ v i)
  (hv : ∀ i, label i ≠ none → v i = 0)

include hQ hM hv in
theorem order_dvd (hx : x ∈ orderLevel (fun i => Q i ^ (v i + e i)) b label) :
    M ^ 2 ∣ 2 * x.val.re - 2 := by
  obtain ⟨s, hs⟩ := order_signs _ label hx
  apply dvd_of_rows (fun i => (Q i ^ v i) ^ 2)
    (fun _ _ hij => (hQ hij).pow.pow)
  · rw [← Ideal.span_singleton_pow, hM, prod_pow]
  intro i
  by_cases hi : label i = none
  · have h := hs i
    rw [ite_eq_right (by simp [hi]), ← pow_mul] at h
    rw [← pow_mul]
    exact Ideal.pow_le_pow_right (by omega : v i * 2 ≤ (v i + e i) * 2) h
  · rw [hv i hi, pow_zero, one_pow, Ideal.one_eq_top]
    exact Submodule.mem_top

include hQ hM in
theorem positive_overlap {z : S} (hz : M ^ 2 ∣ z - 2)
    (i : ι) (w : ℕ) (hi : z - 2 ∈ (Q i ^ (v i + w)) ^ 2) :
    z - 2 ∈ Ideal.span {M ^ 2} * (Q i ^ (2 * w)) := by
  let B := ∏ j ∈ univ.erase i, Q j ^ v j
  have he : Ideal.span {M} = B * Q i ^ v i :=
    hM.trans (prod_erase_mul _ (fun j => Q j ^ v j) (mem_univ i)).symm
  have hc : IsCoprime B (Q i ^ (v i + w)) :=
    IsCoprime.prod_left (fun j hj => (hQ (mem_erase.mp hj).1).pow)
  have hB : z - 2 ∈ B ^ 2 := by
    have h := Ideal.mem_span_singleton.mpr hz
    rw [← Ideal.span_singleton_pow, he, mul_pow] at h
    exact Ideal.mul_le_left h
  rw [← Ideal.span_singleton_pow, he, mul_pow, mul_assoc, mul_comm 2 w,
    pow_mul, ← mul_pow, ← pow_add, Ideal.mul_eq_inf_of_isCoprime hc.pow]
  exact ⟨hB, hi⟩

include hQ hM hv in
theorem order_slots (hx : x ∈ orderLevel (fun i => Q i ^ (v i + e i)) b label)
    (u : κ → ι) (σ : κ → S →+* A)
    (hk : ∀ i, RingHom.ker (σ i) = Q (u i) ^ (2 * e (u i)))
    (τ : κ → κ) (ht : Function.Involutive τ)
    (hl : ∀ i, label (u (τ i)) = label (u i))
    (hn : ∀ i, label (u i) ≠ none →
      τ i ≠ i ∧ IsUnit (σ i M) ∧ σ (τ i) M ^ 2 = -(σ i M ^ 2)) :
    SignedSlots σ M (2 * x.val.re) := by
  have hd := order_dvd hQ hM hv hx
  obtain ⟨s, hs⟩ := order_signs _ label hx
  let neg := fun i => ∃ j, label (u i) = some j ∧ s j = -1
  have htneg (i : κ) : neg (τ i) ↔ neg i := by simp only [neg, hl]
  have hneg (i : κ) (hi : neg i) : σ i (2 * x.val.re) = -2 := by
    have h := hs (u i)
    rw [ite_eq_left hi, ← pow_mul] at h
    have hker : 2 * x.val.re + 2 ∈ RingHom.ker (σ i) := by
      rw [hk]
      exact Ideal.pow_le_pow_right (by omega : 2 * e (u i) ≤ (v (u i) + e (u i)) * 2) h
    have hi' := RingHom.mem_ker.mp hker
    rw [map_add, map_ofNat] at hi'
    exact eq_neg_of_add_eq_zero_left hi'
  let ρ := fun i => if neg i then τ i else i
  have hρ : Function.Involutive ρ := by
    intro i
    by_cases hi : neg i
    · simp only [ρ, ite_eq_left hi, ite_eq_left ((htneg i).mpr hi), ht i]
    · simp only [ρ, ite_eq_right hi]
  refine ⟨ρ, hρ, fun i => ?_⟩
  by_cases hi : neg i
  · have hi' : label (u i) ≠ none := by
      obtain ⟨j, hj, _⟩ := hi
      simp [hj]
    obtain ⟨he, hu, hsq⟩ := hn i hi'
    right
    rw [show ρ i = τ i from ite_eq_left hi]
    exact ⟨he, hu, hneg i hi, hneg (τ i) ((htneg i).mpr hi), hsq⟩
  · left
    refine ⟨ite_eq_right hi, ?_⟩
    have h := hs (u i)
    rw [ite_eq_right hi] at h
    rw [hk]
    exact positive_overlap hQ hM hd (u i) _ h

end EveryGenus37.Trace
