import Density.RealBox
import Density.TraceBasis

open NumberField Module
open scoped NumberField nonZeroDivisors Classical
namespace Density
open Box

/-- The translated strict open-box theorem, Split §3. -/
theorem ideal_box : IdealBoxInput := by
  intro E ef en et I hI c w hw hb
  have hcard := Embeddings.card E ℂ
  let : Nonempty (Place E) := Fintype.card_pos_iff.mp (finrank_pos.trans_eq hcard.symm)
  have hn : 0 < I.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hδ := Int.natAbs_pos.mpr (discr_ne_zero E)
  have hd : 0 < (discr E).natAbs * (I.absNorm:ℝ) := by positivity
  obtain ⟨b,hb'⟩ := ideal_basis I hI
  obtain ⟨x,hx,hbox⟩ := translated_box (dualMatrix b) _ hd (norm_separation hI b hb') c w hw
    (by rw [show Fintype.card (Place E) = finrank ℚ E from hcard,← mul_assoc]; exact hb)
  choose n hn' using hx
  have hn'' : (fun i => (n i:ℝ)) = (dualMatrix b).mulVec x := funext hn'
  have hmatrix : (primalMatrix b).mulVec (fun i => (n i:ℝ)) = x := by
    rw [hn'',Matrix.mulVec_mulVec,mul_eq_one_comm.mp (dual_inverse b),Matrix.one_mulVec]
  have hlin := lin_mem b n
  rw [← hb'] at hlin
  obtain ⟨y,hy,he⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 E)⁰ (I := I) (P := E)).mp hlin
  refine ⟨y,hy,fun σ => ?_⟩
  change (y:E) = lin b n at he
  rw [he,embed_lin]
  have ht : ∑ i, (n i:ℝ) * (σ (b i)).re = x σ := by
    rw [← congrFun hmatrix σ]
    change _ = ∑ i, (σ (b i)).re * (n i:ℝ)
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [ht]
  exact hbox σ

end Density
