import EveryGenus37.SlitMany
import EveryGenus37.SlitFill
import EveryGenus37.SlitEmbedded

/-!
Contractions in the simultaneous-cut space for paths already off the
banks. For lifts of a closed loop the final deck element must be trivial
by the original lower bound on systole. Deck translates of all directed
slits satisfy the separation used in the compact filling argument.
-/

open Set Density
open scoped UpperHalfPlane unitInterval ENNReal

noncomputable section
namespace EveryGenus37.Slit

variable {ι : Type*} {W : ι → Frames} {L : ℝ}

def canonicalLift (W : ι → Frames) (L : ℝ) (z : ℍ) : Many W L :=
  ⟨(z, fun i => canonical (W i) L z), fun _ => canonical_mem _ _ _⟩

theorem canonical_lift_of_away (hL : 0 < L) (x : Many W L) (hx : x.val.1 ∉ cuts W L) :
    canonicalLift W L x.val.1 = x := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun i => ?_)
  exact canonical_unique hL (fun s hs h => hx (mem_iUnion.mpr ⟨i,s,hs,h.symm⟩)) (x.property i)

theorem canonical_lift_continuous {A : Type*} [TopologicalSpace A] (hL : 0 < L)
    {f : A → ℍ} (hf : Continuous f) (havoid : ∀ x, f x ∉ cuts W L) :
    Continuous (fun x => canonicalLift W L (f x)) := by
  refine Continuous.subtype_mk (hf.prodMk (continuous_pi ?_)) _
  intro i
  exact canonical_continuous (W i) hL hf
    (fun x s hs he => havoid x (mem_iUnion.mpr ⟨i,s,hs,he.symm⟩))

theorem contract_narrow (hL : 0 < L) (sep : Spaced W L)
    (c : C(I, Many W L)) (hz : (c 0).val.1 = (c 1).val.1)
    (hdist : ∀ s t, dist (c s).val.1 (c t).val.1 < L / 2)
    (homit : ∀ t, (c t).val.1 ∉ cuts W L) :
    c.HomotopicRel (ContinuousMap.const I (c 0)) {0,1} := by
  let z (t : I) := (c t).val.1
  have hc : Continuous z := continuous_fst.comp (continuous_subtype_val.comp c.continuous)
  obtain ⟨H,hH,h0,h1,hs,ht,ha⟩ := fill_narrow hL sep hc hz hdist homit
  have lift (t : I) := canonical_lift_of_away hL (c t) (homit t)
  refine ⟨{ toFun := fun p => canonicalLift W L (H p)
            continuous_toFun := canonical_lift_continuous hL hH ha
            map_zero_left := fun t => by rw [h0]; exact lift t
            map_one_left := fun t => by rw [h1]; exact lift 0
            prop' := ?_ }⟩
  intro t x hx
  change canonicalLift W L (H (t,x)) = c x
  rcases hx with rfl | hx
  · rw [hs]; exact lift 0
  · rw [mem_singleton_iff] at hx
    subst x
    rw [ht]
    change canonicalLift W L ((c 0).val.1) = c 1
    rw [hz]
    exact lift 1

theorem contract_lift (hL : 0 < L) (sep : Spaced W L)
    (c : C(I, Many W L)) (hz : (c 0).val.1 = (c 1).val.1)
    (hlen : eVariationOn (fun t => (c t).val.1) univ < ENNReal.ofReal L)
    (homit : ∀ t, (c t).val.1 ∉ cuts W L) :
    c.HomotopicRel (ContinuousMap.const I (c 0)) {0,1} :=
  contract_narrow hL sep c hz (loop_diameter _ hz hlen) homit

variable {p : ℕ} {X : Surface p}

def translates (X : Surface p) (a : ι → Frames) (k : ι × X.Γ) : Frames :=
  (k.2 : Frames) * a k.1

theorem translates_spaced (hL : 0 < L) (hx : L ≤ sys X) (a : ι → Frames)
    (hd : ∀ i j, i ≠ j → ∀ s ∈ Icc 0 (L / 2), ∀ t ∈ Icc 0 (L / 2),
      ∀ γ : X.Γ, L / 4 < dist (path (a i) s) (γ • path (a j) t)) :
    Spaced (translates X a) L := by
  rintro ⟨i,γ⟩ ⟨j,δ⟩ hne s hs t ht
  have le : L / 4 ≤ dist (path (a i) s) ((γ⁻¹ * δ) • path (a j) t) := by
    by_cases hij : i = j
    · subst j
      have h : γ⁻¹ * δ ≠ 1 := by
        intro he
        exact hne (Prod.ext rfl ((inv_mul_eq_one.mp he)))
      have hc : Directed (path (a i)) L := fun u _ v _ => path_isometry _ u v
      exact le_trans (by linarith : L / 4 ≤ L / 2) (other_lift_cost hx hc hs ht _ h)
    exact (hd i j hij s hs t ht _).le
  change L / 4 ≤ dist (((γ : Frames) * a i) • vertical s) (((δ : Frames) * a j) • vertical t)
  rw [mul_smul, mul_smul, ← dist_smul (γ : Frames)⁻¹, inv_smul_smul, ← mul_smul]
  exact le

/-- A lift with deck-related endpoints and length below the old
systole contracts in the simultaneous cut model, when off the banks. -/
theorem short_lift_contracts (hL : 0 < L) (hx : L ≤ sys X) (sep : Spaced W L)
    (c : C(I, Many W L)) (γ : X.Γ) (hγ : (c 1).val.1 = γ • (c 0).val.1)
    (hlen : eVariationOn (fun t => (c t).val.1) univ < ENNReal.ofReal L)
    (homit : ∀ t, (c t).val.1 ∉ cuts W L) :
    γ = 1 ∧ c.HomotopicRel (ContinuousMap.const I (c 0)) {0,1} := by
  have he : γ = 1 := by
    by_contra h
    have hd := edist_lt_ofReal.mp ((eVariationOn.edist_le (fun t => (c t).val.1)
      (mem_univ (0 : I)) (mem_univ (1 : I))).trans_lt hlen)
    rw [hγ] at hd
    exact hd.not_ge (Transfer.lower hx _ h _)
  rw [he, one_smul] at hγ
  exact ⟨he, contract_lift hL sep c hγ.symm hlen homit⟩

end EveryGenus37.Slit

