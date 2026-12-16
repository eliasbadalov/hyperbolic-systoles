import EveryGenus37.TraceProfile
import EveryGenus37.TracePowerGap

/-! Nontriviality of the signed and detector slots. -/

namespace EveryGenus37.Trace

variable {S : Type} [CommRing S] {ι J : Type*}
  {Q : ι → Ideal S} {e : ι → ℕ} {label : ι → Option J}

theorem label_nontrivial (ho : ∀ i, (2 : S) ∉ Q i) (v : ι → ℕ)
    (he : ∀ i, label i ≠ none → e i ≠ 0)
    (hl : ∀ j, ∃ i, label i = some j) :
    ∀ j, ∃ i, label i = some j ∧ (2 : S) ∉ Q i ^ (v i + e i) := by
  intro j
  obtain ⟨i, hi⟩ := hl j
  have h := he i (by simp [hi])
  exact ⟨i, hi, fun h2 => ho i (Ideal.pow_le_self (by omega : v i + e i ≠ 0) h2)⟩

theorem order_detector_exclusion (b : S) (ho : ∀ i, (2 : S) ∉ Q i)
    (v : ι → ℕ) (i : ι) (hi : label i = none) (he : e i ≠ 0) :
    -1 ∉ orderLevel (fun j => Q j ^ (v j + e j)) b label :=
  detector_exclusion _ b label i hi (fun h2 =>
    ho i (Ideal.pow_le_self (by omega : v i + e i ≠ 0) h2))

end EveryGenus37.Trace
