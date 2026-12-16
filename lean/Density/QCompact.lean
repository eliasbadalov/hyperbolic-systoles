import Density.QTile

open NumberField Module Matrix UpperHalfPlane MeasureTheory Finset
open scoped NumberField MatrixGroups UpperHalfPlane Classical Pointwise
noncomputable section
namespace Density.Quat

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    {σ : Places E} {b : 𝓞 E} {R : ℝ}

structure Family (b : 𝓞 E) (R : ℝ) where
  reps : normList E R → Finset (Order b)
  covers : ∀ a, RepresentsNorm (reps a) a.val

omit [IsTotallyReal E] in
theorem has_family (b : 𝓞 E) (R : ℝ) : Nonempty (Family b R) := by
  choose t ht using fun a : normList E R => finite_classes b a.property.1
  exact ⟨t,ht⟩

def Family.region (F : Family b R) (s : Signature σ (-1) b) : Set ℍ :=
  ⋃ a, ⋃ y ∈ F.reps a, tile s R y

theorem Family.compact (F : Family b R) (s : Signature σ (-1) b) :
    IsCompact (F.region s) := by
  let : Finite (normList E R) := (finite_normList R).to_subtype
  exact isCompact_iUnion fun a => (F.reps a).isCompact_biUnion fun y _ => compact_tile s R y

theorem Family.meets (F : Family b R) (s : Signature σ (-1) b)
    (hr : 0 < R) (h : covol b < R^(4*finrank ℚ E)) (z : ℍ) :
    ∃ u, s.action u • z ∈ F.region s := by
  obtain ⟨t,ht,hs⟩ := many_short s z.toSL2R (M := 1) zero_le_one hr (by rwa [one_mul])
  obtain ⟨x,hx,hn⟩ := Finset.exists_mem_ne
    (by exact_mod_cast ht : 1 < t.card) (0 : Order b)
  let a : normList E R := ⟨nrd x,s.norm_ne hn,(hs x hx).2⟩
  obtain ⟨y,hy,u,hu⟩ := (F.covers a).2 x rfl
  have hy' : nrd y ≠ 0 := ((F.covers a).1 y hy).trans_ne a.property.1
  have htile := tile_entry s z hy' u (R := R) (by rw [← hu]; exact (hs x hx).1)
  exact ⟨u,Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion₂.mpr ⟨y,hy,htile⟩⟩⟩

/-- Qualitative cocompactness of the explicit integral norm-one group,
independent of all discriminant bounds and arithmetic rank estimates. -/
theorem compact_cover (s : Signature σ (-1) b) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ u, s.action u • z ∈ K := by
  let R := covol b + 1
  have h0 := covol_pos (b := b) (fun e => s.split.ne' (by rw [e,map_zero]))
  have h1 : 1 ≤ R := by unfold R; linarith
  have hr : covol b < R^(4*finrank ℚ E) := by
    have hn : 1 ≤ 4 * finrank ℚ E := by have := finrank_pos (R := ℚ) (M := E); omega
    exact (lt_add_one _).trans_le (by
      change R ≤ _
      simpa using pow_le_pow_right₀ h1 hn)
  obtain ⟨F⟩ := has_family b R
  exact ⟨F.region s,F.compact s,F.meets s (zero_lt_one.trans_le h1) hr⟩

end Density.Quat
