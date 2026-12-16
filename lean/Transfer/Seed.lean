import Transfer.Factors
import Transfer.Nested
import Transfer.BaseBudget
import Density.QGroup
import Density.Concrete
import Density.MarkedNorm

open Real Density NumberField Module
open scoped NumberField MatrixGroups
namespace Transfer

variable {E k : Type} [Field E] [NumberField E] [Field k] [NumberField k] [Algebra k E]
    {σ : E →+* ℂ} {a : ℕ} {s : Primes.Lists a} {g m : ℕ}
    {H : ℕ → Subgroup (E ≃ₐ[k] E)} {v : Layout k E s.level}

structure Seed (o : FullGroup σ) (g m : ℕ) where
  c : 𝓞 E
  b : 𝓞 E
  e : o.units ≃* Quat.Ones c b
  trace : ∀ x, o.tr x = 2 * (e x).val.re
  J : Subgroup o.units
  fin : J.FiniteIndex
  N : ℕ
  l : ℕ
  count : 4*l = finrank ℚ E * U
  idx : J.index * 2^l ≤ N^3
  norm : log N ≤ ((A:ℝ)+5)*Density.scale (finrank ℚ E)
  factor : 𝓞 E
  normLower : 450000000000 * Density.scale (finrank ℚ E) ≤ log (Ideal.span {factor}).absNorm
  nonzero : factor ≠ 0
  coprime : ∀ i j, IsCoprime (extra i j : 𝓞 E) factor
  principal : ∀ x ∈ J, factor^2 ∣ o.tr x - 2
  high : ∀ x : o.units, x ∈ J → x ≠ 1 → ∀ i j : ℕ,
    3^m ≤ 3^i * 5^j → e x ∈ Congruence.principal c b (extra i j : 𝓞 E) →
      2 * exp (upperLength g / 2) < |realTrace (o.split x)|

set_option maxRecDepth 4096 in
theorem make_seed [IsTotallyReal E] [IsGalois k E]
    (w : Window g (finrank ℚ E) m)
    (hδ : (discr E).natAbs ≤ 2^(C*finrank ℚ E))
    {b : 𝓞 E} (sig : Quat.Signature σ (-1) b) (hne : b ≠ 0)
    (hb : ((Ideal.span {b}).absNorm:ℝ) ≤ (2:ℝ)^(300000 * finrank ℚ E))
    (K : Set UpperHalfPlane) (hK : IsCompact K)
    (ho : ∀ z : UpperHalfPlane, ∃ x, sig.action x • z ∈ K)
    (hk : finrank ℚ k = 2) (hv : Covers s H v)
    (hc : ∀ j ≤ r, Nat.card (H j) = 2^j) (hm : ∀ j < r, H j ≤ H (j+1)) :
    Nonempty (Seed (sig.group K hK ho) g m) := by
  obtain ⟨m₀,h₀⟩ := v.choose_class
  obtain ⟨z,hz,hcop,hz0,hlower,hvol,hlarge⟩ := level_family s hδ b hne hb m₀
    (Layout.class_coprime (h₀ m₀ (by rw [sub_self]; exact dvd_zero _))) σ
    ((3:ℝ)^m) (by positivity)
  have fit := h₀ z hz
  obtain ⟨u,v',hw⟩ := fit.binary_norm hz0 hcop.of_mul_right_left
  have red := sig.reduction K hK ho (levelIdeal s.level z) hw
  let o := sig.group K hK ho
  obtain ⟨J,l,hf,hc',hi,hprincipal,htrace⟩ := signed_family o red hk hv fit hz0 hc hm
  let e : o.units ≃* Quat.Ones (-1) b := (Quat.identify (-1) b).symm
  have hnz : z ≠ 0 := fun h => hz0 (by unfold fullLevel; rw [h,mul_zero])
  refine ⟨⟨-1,b,e,fun _ => rfl,J,hf,_,l,hc',hi,hvol,z,hlower,hnz,
    avoids_multiplier hcop,hprincipal,?_⟩⟩
  intro x hx hx' i j hpow hmem
  have hY : (3:ℝ)^m ≤ (extra i j:ℝ) := by
    exact_mod_cast hpow.trans (extra_lb i j)
  have hgap : 0 < upperLength g := by
    have : 0 < log g := log_pos (by exact_mod_cast (show 1 < g from w.genus))
    unfold upperLength
    positivity
  have hdepth : (extra i j : 𝓞 E)^2 ∣ o.tr x - 2 := Congruence.trace_depth hmem
  obtain ⟨h₁,h₂⟩ := hlarge (extra i j) hY
  exact htrace x hx hx' _ (avoids_markers s i j) (avoids_multiplier hcop i j)
    hdepth _ (one_le_exp_iff.mpr (by positivity))
    ((mul_le_mul_of_nonneg_right w.native_cutoff.le (by positivity)).trans h₁) h₂

end Transfer
