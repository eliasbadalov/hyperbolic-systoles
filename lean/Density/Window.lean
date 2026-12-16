import Density.LogDirection

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]
open NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
namespace Balance

structure Window (K : Type) [Field K] [NumberField K] where
  R : ℝ
  pos : 0 < R
  cover : ∀ d : logSpace K, ∃ u : (𝓞 K)ˣ, ‖d + shift u‖ + 1 ≤ R

set_option backward.isDefEq.respectTransparency.types false in
theorem window_exists (K : Type) [Field K] [NumberField K] : Nonempty (Window K) := by
  let B := (basisUnitLattice K).ofZLatticeBasis ℝ
  obtain ⟨C,hC⟩ := (ZSpan.fundamentalDomain_isBounded B).exists_norm_le
  refine ⟨⟨|C|+1,by positivity,?_⟩⟩
  intro d
  obtain ⟨⟨e,h₁⟩,h₂,-⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain B d
  have hu : e ∈ unitLattice K := by
    rwa [← Module.Basis.ofZLatticeBasis_span ℝ (unitLattice K)]
  obtain ⟨a,_,ha⟩ := hu
  have he : shift a.toMul = e := ha
  refine ⟨a.toMul,?_⟩
  rw [he,add_comm d]
  exact add_le_add_left ((hC (e+d) h₂).trans (le_abs_self _)) _

theorem finite_shifts (K : Type) [Field K] [NumberField K] {r : ℝ} (hr : 0 ≤ r) :
    {u : (𝓞 K)ˣ | ‖shift u‖ ≤ r}.Finite := by
  refine Set.Finite.of_finite_image ?_ (NumberField.Units.coe_injective K).injOn
  refine (Embeddings.finite_of_norm_le K ℂ (Real.exp ((Fintype.card (InfinitePlace K)) * r))).subset ?_
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨u.val.prop,(le_iff_le _ _).mp (fun w => (Real.log_le_iff_le_exp ?_).mp ?_)⟩
  · exact pos_iff.mpr (NumberField.Units.coe_ne_zero u)
  exact (le_abs_self _).trans (log_le_of_logEmbedding_le hr hu w)

namespace Window
variable (p : Window K)

def larger : Window K where
  R := p.R + 1
  pos := by linarith [p.pos]
  cover d := by
    obtain ⟨u,h⟩ := p.cover d
    exact ⟨u,by linarith⟩

def pool : Finset (𝓞 K)ˣ :=
  (finite_shifts K (r := p.R+p.R) (by linarith [p.pos])).toFinset

def live (d : logSpace K) : Finset (𝓞 K)ˣ :=
  p.pool.image (fun v => v * (p.cover d).choose)

theorem live_mem {d : logSpace K} (u : (𝓞 K)ˣ) (hu : ‖d + shift u‖ ≤ p.R) :
    u ∈ p.live d := by
  let v := (p.cover d).choose
  have hv : ‖d + shift v‖ + 1 ≤ p.R := (p.cover d).choose_spec
  refine mem_image.mpr ⟨u/v,?_,div_mul_cancel _ _⟩
  rw [pool,Set.Finite.mem_toFinset]
  have he : shift (u/v) = (d + shift u) - (d + shift v) := by
    rw [add_sub_add_left_eq_sub,eq_sub_iff_add_eq,← shift_mul,div_mul_cancel]
  exact show ‖shift (u/v)‖ ≤ _ by
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hu (by linarith))

end Window
end Balance
end Density.Norms
