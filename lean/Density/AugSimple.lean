import Density.GroupAlgebra
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.SimpleModule.Basic

noncomputable section
namespace Density.GS
open Module Submodule

abbrev GroupRing (G : Type) [Group G] := MonoidAlgebra F₂ G

variable {G : Type} [Group G] {M : Type} [AddCommGroup M] [Module (GroupRing G) M]

theorem fixed_smul {v : M} (hv : ∀ g : G, MonoidAlgebra.of F₂ G g • v = v)
    (x : GroupRing G) :
    x • v = algebraMap F₂ (GroupRing G) (augmentation G x) • v := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [hv, augmentation, MonoidAlgebra.lift_of, MonoidHom.one_apply, map_one, one_smul]
  | add x y hx hy => rw [map_add, map_add, add_smul, add_smul, hx, hy]
  | smul r x hx =>
    rw [map_smul, smul_eq_mul, map_mul, mul_smul, ← hx, ← mul_smul, Algebra.smul_def]

theorem even_card (G : Type) [Group G] (M : Type) [AddCommGroup M] [Module (GroupRing G) M]
    [Finite M] [Nontrivial M] : 2 ∣ Nat.card M := by
  let : Module F₂ M := Module.compHom M (algebraMap F₂ (GroupRing G))
  rw [Module.natCard_eq_pow_finrank (K := F₂), Nat.card_eq_fintype_card, ZMod.card]
  exact dvd_pow_self _ (Module.finrank_pos (R := F₂) (M := M)).ne'

theorem simple_annihilator [Finite M] [IsSimpleModule (GroupRing G) M] (hG : IsPGroup 2 G)
    {a : GroupRing G} (ha : a ∈ aug G) (x : M) : a • x = 0 := by
  have := IsSimpleModule.nontrivial (GroupRing G) M
  let : MulAction G M := MulAction.compHom M (MonoidAlgebra.of F₂ G)
  have h0 : (0 : M) ∈ MulAction.fixedPoints G M :=
    fun g => show MonoidAlgebra.of F₂ G g • (0 : M) = 0 from smul_zero _
  obtain ⟨v,hv,hn⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point M (even_card G M) h0
  have hx : x ∈ Submodule.span (GroupRing G) {v} := by
    rw [IsSimpleModule.span_singleton_eq_top _ hn.symm]
    exact mem_top
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [← mul_smul, fixed_smul (G := G) hv, map_mul, RingHom.mem_ker.mp ha,
    zero_mul, map_zero, zero_smul]

/-- For finite modules of a 2-group in characteristic two it suffices
to generate after passing to coinvariants. -/
theorem generate_of_coinvariants [Finite M] (hG : IsPGroup 2 G)
    (V : Submodule (GroupRing G) M)
    (hV : V ⊔ aug G • (⊤ : Submodule (GroupRing G) M) = ⊤) : V = ⊤ := by
  apply (eq_top_or_exists_le_coatom V).resolve_right
  rintro ⟨B,hB,hVB⟩
  have : IsSimpleModule (GroupRing G) (M ⧸ B) := isSimpleModule_iff_isCoatom.mpr hB
  have : Finite (M ⧸ B) := Finite.of_surjective _ B.mkQ_surjective
  apply hB.1
  apply top_unique
  rw [← hV]
  refine sup_le hVB (Submodule.smul_le.mpr fun a ha x _ => ?_)
  apply (Submodule.Quotient.mk_eq_zero B).mp
  change B.mkQ (a • x) = 0
  rw [map_smul, simple_annihilator hG ha]

end Density.GS
