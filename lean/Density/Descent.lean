import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Tactic.Abel

noncomputable section
namespace Density.Descent

variable {G A : Type} [Group G] [CommGroup A] [MulDistribMulAction G A]

def Cycle (f : G → G → A) : Prop :=
  ∀ g h i, f g h * f (g*h) i = (g • f h i) * f g (h*i)

def cob (c : G → A) (g h : G) := g • c h * c g / c (g*h)

def adjust (f : G → G → A) (c : G → A) (g h : G) := f g h / cob c g h

theorem cob_mul (c d : G → A) (g h : G) :
    cob (c*d) g h = cob c g h * cob d g h := by
  simp only [cob,Pi.mul_apply,smul_mul']
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

theorem cob_cycle (c : G → A) : Cycle (cob c) := by
  intro g h i
  simp only [cob,smul_div',smul_mul',mul_smul,mul_assoc]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

variable {f : G → G → A} {H : Subgroup G} {σ : G}

theorem Cycle.adjusted (hf : Cycle f) (c : G → A) : Cycle (adjust f c) := by
  intro g h i
  unfold adjust
  rw [smul_div',div_mul_div_comm,div_mul_div_comm,hf,cob_cycle c]

theorem adjust_adjust (f : G → G → A) (c d : G → A) :
    adjust (adjust f c) d = adjust f (c*d) := by
  funext g h
  rw [adjust,adjust,adjust,cob_mul]
  simp [div_eq_mul_inv,mul_assoc,mul_comm]

theorem outside (hi : H.index = 2) (hσ : σ ∉ H) {g : G} (hg : g ∉ H) :
    σ⁻¹ * g ∈ H := by
  rw [Subgroup.mul_mem_iff_of_index_two hi,H.inv_mem_iff]
  simp [hg,hσ]

theorem right_clean (hi : H.index = 2) (hσ : σ ∉ H) (hf : Cycle f)
    (hr : ∀ g ∈ H, ∀ h ∈ H, f g h = 1) :
    ∃ c : G → A, ∀ g h, h ∈ H → adjust f c g h = 1 := by
  classical
  let c := fun g : G => if g ∈ H then (1 : A) else (f σ (σ⁻¹ * g))⁻¹
  have hin (g : G) (hg : g ∈ H) : c g = 1 := ite_eq_left hg
  have hout (g : G) (hg : g ∉ H) : c g = (f σ (σ⁻¹ * g))⁻¹ := ite_eq_right hg
  refine ⟨c,fun g h hh => div_eq_one.mpr ?_⟩
  unfold cob
  rw [hin _ hh,smul_one,one_mul]
  by_cases hg : g ∈ H
  · rw [hin _ hg,hin _ (H.mul_mem hg hh),hr _ hg _ hh,div_one]
  have hgh : g*h ∉ H := by
    rw [Subgroup.mul_mem_iff_of_index_two hi]
    simp [hg,hh]
  rw [hout _ hg,hout _ hgh,← mul_assoc,inv_div_inv,eq_div_iff_mul_eq',mul_comm]
  have hx := hf σ (σ⁻¹*g) h
  rw [mul_inv_cancel_left,hr _ (outside hi hσ hg) _ hh,smul_one,one_mul] at hx
  exact hx

theorem constant_out (hi : H.index = 2) (hσ : σ ∉ H) (hf : Cycle f)
    (hr : ∀ g h, h ∈ H → f g h = 1) (g h : G) (hh : h ∉ H) :
    f g h = f g σ := by
  have hm := outside hi hσ hh
  have he := hf g σ (σ⁻¹*h)
  rw [hr _ _ hm,hr _ _ hm,smul_one,mul_one,one_mul,mul_inv_cancel_left] at he
  exact he.symm

def H90 (H : Subgroup G) (A : Type) [CommGroup A] [MulDistribMulAction G A] : Prop :=
  ∀ z : G → A, (∀ g ∈ H, ∀ h ∈ H, z (g*h) = g • z h * z g) →
    ∃ x : A, ∀ g ∈ H, g • x / x = z g

theorem both_clean (hi : H.index = 2) (hσ : σ ∉ H) (hf : Cycle f)
    (hr : ∀ g h, h ∈ H → f g h = 1) (h90 : H90 H A) :
    ∃ c : G → A, ∀ g h, g ∈ H ∨ h ∈ H → adjust f c g h = 1 := by
  classical
  have step (g : G) (h : G) (hh : h ∈ H) : f (g*h) σ = g • f h σ * f g σ := by
    have he := hf g h σ
    have hout : h*σ ∉ H := by rw [Subgroup.mul_mem_iff_of_index_two hi]; simp [hh,hσ]
    rwa [hr _ _ hh,one_mul,constant_out hi hσ hf hr _ _ hout] at he
  obtain ⟨x,hx⟩ := h90 (fun g => f g σ) (fun g _ => step g)
  let c := fun g : G => if g ∈ H then (1 : A) else x
  refine ⟨c,fun g h hm => div_eq_one.mpr ?_⟩
  by_cases hh : h ∈ H
  · simp [hr _ _ hh,cob,c,hh,Subgroup.mul_mem_iff_of_index_two hi]
  have hg := hm.resolve_right hh
  simp [cob,c,hh,hg,Subgroup.mul_mem_iff_of_index_two hi,hx _ hg,constant_out hi hσ hf hr _ _ hh]

structure Inflated (H : Subgroup G) (f : G → G → A) (a : A) : Prop where
  inside : ∀ g h, g ∈ H ∨ h ∈ H → f g h = 1
  outside : ∀ g h, g ∉ H → h ∉ H → f g h = a
  fixed : ∀ g : G, g • a = a

theorem inflate (hi : H.index = 2) (hσ : σ ∉ H) (hf : Cycle f)
    (hr : ∀ g h, g ∈ H ∨ h ∈ H → f g h = 1) : Inflated H f (f σ σ) := by
  have hout (g h : G) (hg : g ∉ H) (hh : h ∉ H) : f g h = f σ σ := by
    have hm := outside hi hσ hg
    have hn : σ⁻¹*g*h ∉ H := by rw [Subgroup.mul_mem_iff_of_index_two hi]; simp [hm,hh]
    have he := hf σ (σ⁻¹*g) h
    rwa [mul_inv_cancel_left,hr _ _ (.inr hm),hr _ _ (.inl hm),smul_one,one_mul,one_mul,
      constant_out hi hσ hf (fun i j hj => hr i j (.inr hj)) _ _ hn] at he
  refine ⟨hr,hout,fun g => ?_⟩
  have he := hf g σ σ
  rw [hr _ _ (.inr (Subgroup.mul_self_mem_of_index_two hi σ)),mul_one] at he
  symm
  by_cases hg : g ∈ H
  · have hgs : g*σ ∉ H := by rw [Subgroup.mul_mem_iff_of_index_two hi]; simp [hg,hσ]
    rwa [hr _ _ (.inl hg),one_mul,hout _ _ hgs hσ] at he
  have hgs : g*σ ∈ H := by rw [Subgroup.mul_mem_iff_of_index_two hi]; simp [hg,hσ]
  rwa [hout _ _ hg hσ,hr _ _ (.inl hgs),mul_one] at he

theorem descend (hi : H.index = 2) (hf : Cycle f) (h90 : H90 H A)
    (hres : ∃ c : G → A, ∀ g ∈ H, ∀ h ∈ H, f g h = cob c g h) :
    ∃ (c : G → A) (a : A), Inflated H (adjust f c) a := by
  obtain ⟨σ,hσ,_⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hi
  obtain ⟨c,hc⟩ := hres
  obtain ⟨d,hd⟩ := right_clean hi hσ (hf.adjusted c)
    (fun g hg h hh => div_eq_one.mpr (hc g hg h hh))
  obtain ⟨b,hb⟩ := both_clean hi hσ ((hf.adjusted c).adjusted d) hd h90
  refine ⟨c*d*b,adjust (adjust (adjust f c) d) b σ σ,?_⟩
  rw [← adjust_adjust,← adjust_adjust]
  exact inflate hi hσ (((hf.adjusted c).adjusted d).adjusted b) hb


theorem split_of_norm (hi : H.index = 2) {c : G → A} {a : A}
    (ha : Inflated H (adjust f c) a) (x : A)
    (hx : ∀ g ∈ H, g • x = x) (hn : ∀ g ∉ H, g • x * x = a) :
    ∃ b : G → A, ∀ g h, f g h = cob b g h := by
  classical
  let d := fun g : G => if g ∈ H then (1:A) else x
  refine ⟨d*c,fun g h => ?_⟩
  rw [cob_mul,← div_eq_iff_eq_mul]
  change adjust f c g h = cob d g h
  by_cases hg : g ∈ H
  · rw [ha.inside _ _ (.inl hg)]
    by_cases hh : h ∈ H <;> simp [cob,d,hg,hh,Subgroup.mul_mem_iff_of_index_two hi,hx _ hg]
  by_cases hh : h ∈ H
  · rw [ha.inside _ _ (.inr hh)]
    simp [cob,d,hg,hh,Subgroup.mul_mem_iff_of_index_two hi]
  rw [ha.outside _ _ hg hh]
  simp [cob,d,hg,hh,Subgroup.mul_mem_iff_of_index_two hi,hn _ hg]

end Density.Descent
