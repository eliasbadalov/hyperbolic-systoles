import Transfer.Amplify
import Transfer.Family
import Transfer.AuxTrace

open Density NumberField Module
open scoped NumberField MatrixGroups
namespace Transfer

variable {E k : Type} [Field E] [NumberField E] [Field k] [NumberField k] [Algebra k E]
    {σ : E →+* ℂ} {a : ℕ} {s : Primes.Lists a} {m : 𝓞 E}
    {H : ℕ → Subgroup (E ≃ₐ[k] E)} {v : Layout k E s.level}

/- A single signed group before imposing the variable levels.
The same index saving applies across all of them. -/
set_option maxRecDepth 4096 in
theorem signed_family [IsGalois k E] [IsTotallyReal E]
    (o : FullGroup σ)
    (red : ∃ u : o.units →* SL(2,𝓞 E ⧸ (levelIdeal s.level m)^2),
      ∀ y : o.units, Ideal.Quotient.mk _ (o.tr y) = Matrix.trace (u y).val)
    (hk : finrank ℚ k = 2) (hv : Covers s H v) (h : v.Fits m)
    (hm0 : fullLevel s.level m ≠ 0)
    (hc : ∀ j ≤ r, Nat.card (H j) = 2^j) (hm : ∀ j < r, H j ≤ H (j+1)) :
    ∃ (J : Subgroup o.units) (l : ℕ), J.FiniteIndex ∧
      4*l = finrank ℚ E * U ∧ J.index * 2^l ≤ (levelIdeal s.level m).absNorm^3 ∧
      (∀ (x : o.units), x ∈ J → m^2 ∣ o.tr x - 2) ∧
      ∀ (x : o.units), x ∈ J → x ≠ 1 → ∀ (y : ℕ), s.level.Coprime y →
        IsCoprime (y:𝓞 E) m → (y:𝓞 E)^2 ∣ o.tr x - 2 → ∀ t : ℝ, 1 ≤ t →
        t * ((2:ℝ)^floorBits)^2 ≤ ‖σ ((y:E) * (fullLevel s.level m:E))‖^2 →
        (∀ φ : E →+* ℂ, φ ≠ σ → (2:ℝ)^floorBits ≤ ‖φ ((y:E) * (fullLevel s.level m:E))‖) →
        2*t < |realTrace (o.split x)| := by
  have : Finite (LevelRing s.level m) := Congruence.finite_residue hm0
  obtain ⟨u,hu⟩ := red
  let f := (dropSquare (levelIdeal s.level m)).comp u
  let S := Layout.signs (RingEquiv.refl (LevelRing s.level m)) h
  let J := S.comap f
  have hcount : 4*Nat.card v.Bit = finrank ℚ E * U := by rw [v.bit_count hk,hv.count]
  have hi := signed_index_le f S _ (Layout.signs_card _ h)
  refine ⟨J,Nat.card v.Bit,by unfold J; infer_instance,hcount,hi,?_,?_⟩
  · intro x hx
    obtain ⟨l⟩ := square_lift (D := s.level) (m := m) (u x) (hu x)
    obtain ⟨w,hw,_⟩ := hv.pairing h l hx
    exact ⟨w,hw⟩
  intro x hx hne y hy hco hd t ht h₁ h₂
  have hx' : (x.val:o.Q) ≠ 1 := fun h1 => hne (Subtype.ext (Units.ext h1))
  obtain ⟨l⟩ := square_lift (D := s.level) (m := m) (u x) (hu x)
  obtain ⟨w,hw,hp⟩ := hv.pairing h l hx
  have he : (o.tr x:E)-2 = (m:E)^2 * (w:E) := by
    have he := congrArg (algebraMap (𝓞 E) E) hw
    rw [map_sub, map_ofNat, map_mul, map_pow] at he
    exact he
  have he' : ‖σ (o.tr x)‖ = |realTrace (o.split x)| := by
    rw [o.splitTrace,Complex.norm_real,Real.norm_eq_abs]
  exact amplified_trace hk s σ m H hc hm _ ⟨o.tr x,w,he,he',o.definite x,hp⟩
    y hy hco hd t ht h₁ h₂ _ hx' (o.characteristic x)

end Transfer
