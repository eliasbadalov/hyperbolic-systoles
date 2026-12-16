import Transfer.Sew.SurfaceOrbitMetric

open SystolicGrowth.Sewn Set Filter
open scoped UpperHalfPlane Topology
namespace Transfer

variable {g : ℕ} (X : ClosedHyperbolicSurface g)

noncomputable def project (z : ℍ) : X.Carrier := Quotient.mk'' z

theorem project_smul (γ : X.deckGroup) (u : ℍ) : project X (γ • u) = project X u :=
  Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨γ,rfl⟩))

theorem project_nearest (z : ℍ) (q : X.Carrier) :
    ∃ w : ℍ, project X w = q ∧ dist z w = dist (project X z) q := by
  obtain ⟨u,rfl⟩ := Quotient.mk_surjective q
  obtain ⟨γ,h⟩ := X.exists_liftOrbitDist_eq_dist z u
  exact ⟨γ • u, project_smul X γ u,h.symm⟩

theorem project_unique {u v : ℍ} (he : project X u = project X v)
    (h : dist u v < X.systole) : u = v := by
  obtain ⟨γ,hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact he))
  by_cases hne : γ = 1
  · simpa only [hne,one_smul] using hγ.symm
  have hb := X.systole_le_displacement γ hne v
  rw [hγ,dist_comm] at hb
  exact (h.not_ge hb).elim

/-- Follow the prescribed lift f by choosing the nearest lift of β.
Uniqueness in the overlap of neighboring charts gives continuity,
without any restriction on the topology of the parameter space. -/
theorem track {A : Type*} [TopologicalSpace A] {r : ℝ} (hr : 2*r < X.systole)
    (f : A → ℍ) (hf : Continuous f) (β : A → X.Carrier) (hb : Continuous β)
    (h : ∀ t, dist (project X (f t)) (β t) ≤ r) :
    ∃ α : A → ℍ, Continuous α ∧ (∀ t, project X (α t) = β t) ∧
      ∀ t, dist (f t) (α t) ≤ r := by
  choose α hα hd using fun t => project_nearest X (f t) (β t)
  have close (t) : dist (f t) (α t) ≤ r := (hd t).trans_le (h t)
  refine ⟨α,continuous_iff_continuousAt.mpr ?_,hα,close⟩
  intro t
  have ev : ∀ᶠ s in 𝓝 t, dist (α t) (α s) = dist (β t) (β s) := by
    have hc : Continuous (fun s => 2*r + dist (f t) (f s) + dist (β t) (β s)) :=
      (continuous_const.add (continuous_const.dist hf)).add (continuous_const.dist hb)
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
      (show 2*r + dist (f t) (f t) + dist (β t) (β t) < X.systole by simpa using hr))] with s hs
    change 2*r + dist (f t) (f s) + dist (β t) (β s) < X.systole at hs
    obtain ⟨w,hw,he⟩ := project_nearest X (α t) (β s)
    rw [hα] at he
    suffices w = α s by rw [← this,he]
    apply project_unique X (hw.trans (hα s).symm)
    have ht := dist_triangle w (α t) (f t)
    rw [dist_comm w (α t),dist_comm (α t) (f t)] at ht
    linarith [close t,close s, dist_triangle w (f t) (f s),dist_triangle w (f s) (α s)]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ev,Metric.tendsto_nhds.mp (hb.continuousAt (x := t)) ε hε] with s he hs
  rwa [dist_comm,he,dist_comm]

end Transfer
