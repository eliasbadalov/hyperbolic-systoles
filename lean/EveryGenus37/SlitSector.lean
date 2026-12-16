import EveryGenus37.SlitRaw
import EveryGenus37.SlitChart
import EveryGenus37.BanksSector

/-! A developed sector provides one letter for each straight chord. -/

open Density Set Metric
open scoped UpperHalfPlane unitInterval ENNReal
noncomputable section
namespace EveryGenus37.Slit
open Banks Conformal

variable {Z : Type} [TopologicalSpace Z] {ι : Type} {p : ℕ} {X : Surface p} {a : ι → Frames}
    {L : ℝ} {J : ι × AddCircle L → Z} {o : Bool} {P : SheetMap X a o J}
    {e : OpenPartialHomeomorph Z ℂ} {T V : Set ℂ} {w : Frames} {s : ℝ}
    {b : Bool} {m : ℕ} {D : Edges (@id Z)} {B : ℝ}

theorem sector_chord (dev : Develops P.send e T w s b m) (hV : Convex ℝ V)
    (hv : V ⊆ T) (ht : V ⊆ e.target) (hB : 0 ≤ B)
    (step : ∀ x y f d, P.Step x y f d → D o x y f d)
    {x y : ℂ} (hx : x ∈ V) (hy : y ∈ V)
    (cost : eVariationOn (fun t : I => diskPoint w s b
      (((1-(t:ℝ)) • x + (t:ℝ) • y)^m)) univ ≤ ENNReal.ofReal (B * dist x y)) :
    Chord D e x y (B * dist x y) := by
  obtain ⟨f,hf,he⟩ := dev
  let r (t : I) : ℂ := (1-(t:ℝ)) • x + (t:ℝ) • y
  have hr (t : I) : r t ∈ V :=
    hV hx hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  let l : C(I,T) := ⟨fun t => ⟨r t,hv (hr t)⟩,
    Continuous.subtype_mk (show Continuous r by unfold r; fun_prop) _⟩
  let c : Path (f (l 0)) (f (l 1)) := ⟨f.comp l,rfl,rfl⟩
  have h0 : P.send (f (l 0)) = e.symm x := by
    rw [hf]; exact congrArg e.symm (show r 0 = x by simp [r])
  have h1 : P.send (f (l 1)) = e.symm y := by
    rw [hf]; exact congrArg e.symm (show r 1 = y by simp [r])
  let k := (c.map P.send.continuous).cast h0.symm h1.symm
  refine ⟨k,?_,1,B * dist x y,le_rfl,Word.single (step _ _ _ _ ?_)⟩
  · intro t
    change P.send (f (l t)) ∈ e.source
    rw [hf]
    exact e.map_target (ht (hr t))
  · refine ⟨mul_nonneg hB dist_nonneg,_,_,c,h0,h1,rfl,?_⟩
    have eq : (fun t => (c t).val.1) = (fun t => diskPoint w s b (r t ^ m)) :=
      funext fun t => he (l t)
    rw [eq]
    exact cost

end EveryGenus37.Slit

