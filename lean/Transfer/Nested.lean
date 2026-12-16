import Transfer.ExactCover
import Transfer.Uniform

open Density Real
open scoped MatrixGroups UpperHalfPlane
namespace Transfer

theorem Gap.pullback {Γ : Subgroup SL(2,ℝ)} {H : Subgroup Γ} {T : ℝ} (h : Gap H T)
    (K : Subgroup Γ) :
    ∃ U : Subgroup (K.map Γ.subtype), U.index = H.relIndex K ∧ Gap U T := by
  let e := K.equivMapOfInjective Γ.subtype Γ.subtype_injective
  let f := e.symm.toMonoidHom
  refine ⟨(H.subgroupOf K).comap f,?_,?_⟩
  · exact Subgroup.index_comap_of_surjective (H := H.subgroupOf K) (f := f) e.symm.surjective
  · intro x hx hne z
    obtain ⟨y,rfl⟩ := e.surjective x
    change (e.symm (e y)).val ∈ H at hx
    rw [MulEquiv.symm_apply_apply] at hx
    have hn : y.val ≠ 1 := by
      intro he
      exact hne ((congrArg e (Subtype.ext he : y = 1)).trans (map_one e))
    exact h y.val hx hn z

/-- Uniform bounds on subgroups of a single marked base surface.
In the refinement clause the index divisibility must hold after any
previous refinement of the lower stage, including nonnormal covers. -/
structure Native (g n m B : ℕ) where
  base : 0 < B
  upper : log B ≤ 2035948124039 * Density.scale n
  X : Surface (B+1)
  area : Area X
  level : ℕ → ℕ → Subgroup X.Γ
  degree : ∀ i j, (level i j).index ∣ radix n^i * (5^(3*n))^j
  high : ∀ i j, 3^m ≤ 3^i * 5^j → Gap (level i j) (upperLength g)
  low : ∀ i : Fin 460000000000, Gap (level (m-i.val) 0) (lowerLength g)
  refineIndex : ∀ (i : Fin 460000000000) (K : Subgroup X.Γ), K ≤ level (m-i.val) 0 →
    (level m 0).relIndex K ∣ radix n^i.val

variable {g n m B : ℕ}

/-- Complete the base to an integer multiple in a dyadic interval.
This normalization is paid for by ordinary cyclic covers of the pieces. -/
theorem pad_base (hn : 0 < n) (hb : 0 < B)
    (hu : log B ≤ 2035948124039 * Density.scale n) :
    ∃ a : ℕ, 0 < a ∧ 2035948124039 * Density.scale n ≤ log (a*B : ℕ) ∧
      log (a*B : ℕ) ≤ 2035948124040 * Density.scale n := by
  let T : ℕ := 2^(2035948124039*n)
  have ht : 0 < T := by unfold T; positivity
  have he : log T = 2035948124039 * Density.scale n := by
    unfold T Density.scale
    rw [Nat.cast_pow,log_pow]
    push_cast
    ring
  have hb' : B ≤ T := by
    exact_mod_cast (log_le_log_iff (by positivity : (0:ℝ) < B)
      (by positivity : (0:ℝ) < T)).mp (hu.trans_eq he.symm)
  let a := T/B+1
  have ha : 0 < a := Nat.succ_pos _
  have hl : T ≤ a*B := by
    unfold a
    rw [Nat.add_mul,one_mul,mul_comm]
    have := Nat.mod_add_div T B
    have := Nat.mod_lt T hb
    omega
  have hh : a*B ≤ 2*T := by
    unfold a
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self T B
    omega
  refine ⟨a,ha,he.ge.trans (log_le_log (by positivity) (by exact_mod_cast hl)),?_⟩
  have hx := log_le_log (by positivity : (0:ℝ) < (a*B:ℕ))
    (show ((a*B:ℕ):ℝ) ≤ 2*T by exact_mod_cast hh)
  rw [log_mul (by norm_num) (by positivity),he] at hx
  have hs : log 2 ≤ Density.scale n :=
    le_mul_of_one_le_left (log_pos (by norm_num)).le (by exact_mod_cast hn)
  linarith

theorem native_blocks (topology : SurfaceAreaInput) (w : Window g n m)
    (D : Native g n m B) : ∃ C, Nonempty (Blocks g n m C) := by
  have hp : 0 < radix n := by unfold radix; positivity
  have hpos : 0 < log g := log_pos (by exact_mod_cast (show 1 < g from w.genus))
  have ht : 0 < upperLength g := by unfold upperLength; positivity
  have ht' : 0 < lowerLength g := by unfold lowerLength; positivity
  have hb := D.base
  have hg : 2 ≤ B+1 := by omega
  obtain ⟨c,hc,hl,hu⟩ := pad_base w.positive hb D.upper
  refine ⟨c*B,⟨⟨Nat.mul_pos hc hb,hl,hu,?_,?_⟩⟩⟩
  · intro i a ha
    let d := a * c * (radix n ^ i.val * cofactor n i)
    have hd : 0 < d := by unfold d cofactor; positivity
    have hdiv : (D.level i.val (padding i)).index ∣ d :=
      (D.degree _ _).trans (dvd_mul_left _ _)
    have he : a * (c*B * (radix n^i.val * cofactor n i)) = d * (B+1-1) := by
      unfold d
      rw [Nat.add_sub_cancel]
      ring
    rw [he]
    obtain ⟨Y,_,hy⟩ := exact_cover topology D.X D.area hg ht _
      (D.high _ _ (padding_bounds i).1) hd hdiv
    exact ⟨Y,hy⟩
  · intro i
    let d := c * radix n^(m-i.val)
    have hd : 0 < d := by unfold d; positivity
    have hdiv : (D.level (m-i.val) 0).index ∣ d := by
      apply dvd_mul_of_dvd_right
      simpa using D.degree (m-i.val) 0
    obtain ⟨K,hK,hidx⟩ := exact_index topology D.X D.area hg ht' _ (D.low i) hd hdiv
    have : K.FiniteIndex := ⟨hidx.trans_ne hd.ne'⟩
    have he : c*B * radix n^(m-i.val) = K.index * (B+1-1) := by
      rw [Nat.add_sub_cancel,hidx]
      unfold d
      ring
    rw [he]
    obtain ⟨Y,hY,ha,hy⟩ := cover topology D.X D.area (region D.X) hg K ht'
      ((D.low i).mono hK).map
    have hh := D.high m 0 (by simp)
    have hex : ∃ U : Subgroup Y.Γ, U.index = (D.level m 0).relIndex K ∧ Gap U (upperLength g) := by
      rw [hY]
      exact hh.pullback K
    obtain ⟨U,hU,hu⟩ := hex
    have hle : 2 ≤ K.index * (B+1-1) + 1 := by
      rw [hidx,Nat.add_sub_cancel]
      have := Nat.mul_pos hd hb
      omega
    obtain ⟨V,hV,hidxV⟩ := exact_index topology Y ha hle ht U hu (pow_pos hp i.val)
      (hU.symm ▸ D.refineIndex i K hK)
    exact ⟨Y,hy,V,hidxV,(hu.mono hV).map⟩

end Transfer
