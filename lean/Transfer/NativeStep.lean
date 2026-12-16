import Transfer.Stage
import Transfer.Push
import Transfer.NativeGeometry
import Transfer.Sew.FermiDiskPositiveWinding

open Filter SystolicGrowth.Sewn
namespace Transfer

theorem folding_of_marking
    (realized : ∀ᶠ g : ℕ in atTop, ∀ {h : ℕ} (X : Density.Surface (h+1))
      (P : TwoPrep g h X), Nonempty (Realization P)) :
    ∀ᶠ g in atTop, FoldBound g := by
  filter_upwards [two_budget,realized] with g b h
  exact fold_of_realization b midpoint
    (orientedFermiDiskHomeomorph 0 1 1 one_pos one_pos) push h

theorem gain_of_marked_doubles (area : MarkedArea) (chain : PreparedChain)
    (realized : ∀ᶠ g : ℕ in atTop, ∀ {h : ℕ} (X : Density.Surface (h+1))
      (P : TwoPrep g h X), Nonempty (Realization P)) :
    AllGenusGain (1/400000) :=
  gain_of_fold area chain (folding_of_marking realized)

end Transfer
