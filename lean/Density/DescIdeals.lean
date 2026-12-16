import Density.IdealDescent
import Density.NormClasses

open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
noncomputable section
namespace Density.Norms

variable {k M : Type} [Field k] [Field M] [NumberField k] [NumberField M]
    [Algebra k M]

theorem rad_squarefree {D : Ideal (𝓞 M)} (hd : D ≠ 0) : Squarefree D.radical := by
  have hn : D.radical ≠ 0 := fun h => hd (bot_unique (Ideal.le_radical.trans h.le))
  apply IsRadical.squarefree hn
  intro n X he
  rw [Ideal.dvd_iff_le] at he ⊢
  exact fun x hx => D.radical_isRadical ⟨n, he (Ideal.pow_mem_pow hx n)⟩

omit [NumberField k] [NumberField M] in
theorem rad_fixed {D : Ideal (𝓞 M)} (g : M ≃ₐ[k] M) (h : g • D = D) :
    g • D.radical = D.radical := by
  have hh (f : M ≃ₐ[k] M) (hf : f • D = D) : f • D.radical ≤ D.radical := by
    rw [Ideal.pointwise_smul_def] at hf ⊢
    exact (Ideal.map_radical_le (I := D) _).trans (by rw [hf])
  refine le_antisymm (hh g h) ?_
  have hi := hh g⁻¹ (by exact (congrArg (g⁻¹ • ·) h.symm).trans (inv_smul_smul _ _))
  calc
    _ = g • g⁻¹ • D.radical := (smul_inv_smul g D.radical).symm
    _ ≤ g • D.radical := Ideal.map_mono hi

theorem descend [IsGalois k M] (hu : differentIdeal (𝓞 k) (𝓞 M) = ⊤)
    {D : Ideal (𝓞 M)} (hd : D ≠ 0) (hs : ∀ g : M ≃ₐ[k] M, g • D = D) :
    ∃ I : Ideal (𝓞 k), I.map (algebraMap (𝓞 k) (𝓞 M)) = D := by
  induction D using (wellFounded_dvdNotUnit (α := Ideal (𝓞 M))).induction with
  | h D ih =>
    by_cases ht : D = ⊤
    · exact ⟨⊤, (Ideal.map_top _).trans ht.symm⟩
    obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr (Ideal.le_radical (I := D))
    have hn : J ≠ 0 := by
      intro hz
      exact hd (by rw [hJ,hz,mul_zero])
    have hf := fun g => rad_fixed g (hs g)
    have hj : ∀ g : M ≃ₐ[k] M, g • J = J := by
      intro g
      have he := hs g
      rw [hJ,smul_mul',hf] at he
      exact mul_left_cancel₀ (rad_squarefree hd).ne_zero he
    have hl : DvdNotUnit J D := ⟨hn,D.radical,
      fun h => ht (Ideal.radical_eq_top.mp (Ideal.isUnit_iff.mp h)),hJ.trans (mul_comm _ _)⟩
    obtain ⟨I,hi⟩ := ih J hl hn hj
    exact ⟨D.radical.under (𝓞 k) * I,by rw [Ideal.map_mul,
      Tower.ideal_descent hu (rad_squarefree hd) hf,hi,← hJ]⟩

namespace Quad
variable (q : Quad k M) [IsGalois k M]

theorem descId (hu : differentIdeal (𝓞 k) (𝓞 M) = ⊤)
    {D : Ideal (𝓞 M)} (hd : D ≠ 0) (h : q.tau • D = D) :
    ∃ I : Id k, (extId M I).val = D := by
  obtain ⟨I,hi⟩ := descend hu hd (fun g => by
    rcases q.cases g with rfl|rfl
    · exact one_smul _ _
    exact h)
  have hn : I ≠ 0 := fun hz => hd (hi.symm.trans (by rw [hz,Ideal.zero_eq_bot,Ideal.map_bot]; rfl))
  exact ⟨⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩,hi⟩

end Quad
end Density.Norms
