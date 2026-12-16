import Density.Characters

noncomputable section
namespace Density.GS
open Module Submodule

variable {G : Type} [Group G]

def Cocycle (α : G → G → F₂) : Prop :=
  ∀ g h k, α g h + α (g*h) k = α h k + α g (h*k)

def Coboundary (α : G → G → F₂) : Prop :=
  ∃ b : G → F₂, ∀ g h, α g h = b g + b h - b (g*h)

/-- Cardinal bound on families of inequivalent central two-cocycles. -/
def CentralBound (G : Type) [Group G] (n : ℕ) : Prop :=
  ∀ (A : Type) [Finite A] (f : A → G → G → F₂),
    (∀ a, Cocycle (f a)) → (∀ a b, Coboundary (f a - f b) → a = b) → Nat.card A ≤ 2 ^ n

namespace Rel
variable (c : FirstCover G)
abbrev Free (G : Type) [Group G] := Fin (generators G) → GroupRing G
abbrev K := LinearMap.ker c.f
abbrev V := K c ⧸ augPart G (K c)

def sectionLift (g : G) : Free G := (c.onto (delta g)).choose

@[simp] theorem lift_eq (g : G) : c.f (sectionLift c g) = delta g := (c.onto (delta g)).choose_spec

local notation "η" => MonoidAlgebra.of F₂ G

def word (g h : G) : K c :=
  ⟨sectionLift c g + η g • sectionLift c h - sectionLift c (g*h), by
    rw [LinearMap.mem_ker,map_sub,map_add,map_smul,lift_eq,lift_eq,lift_eq]
    apply Subtype.ext
    change η g - 1 + η g * (η h - 1) - (η (g*h) - 1) = (0 : GroupRing G)
    rw [map_mul,mul_sub,mul_one]
    abel⟩

def val (φ : Dual F₂ (V c)) : K c →ₗ[F₂] F₂ :=
  φ.comp ((augPart G (K c)).mkQ.restrictScalars F₂)

@[simp] theorem val_translate (φ : Dual F₂ (V c)) (g : G) (w : K c) :
    val c φ (η g • w) = val c φ w := by
  change φ ((augPart G (K c)).mkQ (η g • w)) = _
  rw [quotient_smul,aug_of,one_smul]
  rfl

def obstruction (φ : Dual F₂ (V c)) (g h : G) := val c φ (word c g h)

theorem cycle (φ : Dual F₂ (V c)) : Cocycle (obstruction c φ) := by
  intro g h k
  have hw : word c g h + word c (g*h) k = η g • word c h k + word c g (h*k) := by
    apply Subtype.ext
    simp only [word,Submodule.coe_add,Submodule.coe_smul_of_tower,smul_sub,smul_add,
      ← mul_smul, map_mul,mul_assoc]
    abel
  simpa only [obstruction,map_add,val_translate] using congrArg (val c φ) hw

def tau : GroupRing G →ₗ[F₂] Free G := lin (sectionLift c)

theorem tau_eq (x : GroupRing G) :
    (c.f (tau c x)).val = x - algebraMap F₂ (GroupRing G) (augmentation G x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [tau,lin_of,lift_eq,aug_of,map_one]; rfl
  | add a b ha hb => rw [map_add,map_add,Submodule.coe_add,ha,hb,map_add,map_add]; abel
  | smul r a ha =>
    rw [map_smul,← IsScalarTower.algebraMap_smul (GroupRing G),map_smul,
      Submodule.coe_smul_of_tower,ha,map_smul,smul_eq_mul,smul_eq_mul,map_mul,mul_sub,
      Algebra.smul_def]

def err (w : Free G) : K c :=
  ⟨w - tau c (c.f w).val, by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    apply Subtype.ext
    rw [tau_eq,RingHom.mem_ker.mp (c.f w).property,map_zero,sub_zero]⟩

def rel (g : G) (x : GroupRing G) : K c :=
  ⟨augmentation G x • sectionLift c g + η g • tau c x - tau c (η g * x),by
    rw [LinearMap.mem_ker,map_sub,map_add,← IsScalarTower.algebraMap_smul (GroupRing G),
      map_smul,lift_eq,map_smul,sub_eq_zero]
    apply Subtype.ext
    rw [Submodule.coe_add,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
      tau_eq,tau_eq,map_mul,aug_of,one_mul]
    change algebraMap F₂ (GroupRing G) (augmentation G x) * (η g - 1) +
      η g * (x - algebraMap F₂ (GroupRing G) (augmentation G x)) = _
    rw [mul_sub,mul_one,mul_sub,Algebra.commutes]
    abel⟩

theorem val_rel (φ : Dual F₂ (V c)) (b : G → F₂)
    (h : ∀ g k, obstruction c φ g k = b g + b k - b (g*k)) (g : G)
    (x : GroupRing G) : val c φ (rel c g x) =
    augmentation G x * b g + lin b x - lin b (η g * x) := by
  induction x using MonoidAlgebra.induction_on with
  | of k =>
    have he : rel c g (η k) = word c g k := by
      apply Subtype.ext
      change augmentation G (η k) • sectionLift c g + η g • tau c (η k) - tau c (η g * η k) = _
      rw [aug_of,one_smul,← map_mul,tau,lin_of,lin_of]
      rfl
    rw [he,← map_mul,aug_of,one_mul,lin_of,lin_of]
    exact h _ _
  | add x y hx hy =>
    have he : rel c g (x+y) = rel c g x + rel c g y := by
      apply Subtype.ext
      simp only [rel,Submodule.coe_add,map_add,mul_add,add_smul,smul_add]
      abel
    rw [he,map_add,hx,hy,map_add,map_add,add_mul,mul_add,map_add]
    abel
  | smul r a ha =>
    have he : rel c g (r • a) = r • rel c g a := by
      apply Subtype.ext
      simp only [rel,Submodule.coe_smul_of_tower,map_smul,mul_smul_comm,
        smul_add,smul_sub,smul_eq_mul,mul_smul]
      rw [smul_comm r (η g)]
    rw [he,map_smul,ha,map_smul,map_smul,mul_smul_comm,map_smul]
    simp only [smul_eq_mul]
    ring

def extension (φ : Dual F₂ (V c)) (b : G → F₂) : Free G →ₗ[F₂] F₂ where
  toFun w := val c φ (err c w) + lin b (c.f w).val
  map_add' u v := by
    have he : err c (u+v) = err c u + err c v := by
      apply Subtype.ext
      simp only [err,map_add,Submodule.coe_add]
      abel
    rw [he,map_add,map_add,Submodule.coe_add,map_add]
    abel
  map_smul' r u := by
    have hf : (c.f (r • u)).val = r • (c.f u).val :=
      congrArg Subtype.val ((c.f.restrictScalars F₂).map_smul r u)
    have he : err c (r • u) = r • err c u := by
      apply Subtype.ext
      simp only [err,Submodule.coe_smul_of_tower,hf,map_smul,smul_sub]
    rw [he,map_smul,hf,map_smul,smul_add]
    rfl

theorem extension_translate (φ : Dual F₂ (V c)) (b : G → F₂)
    (h : ∀ g k, obstruction c φ g k = b g + b k - b (g*k)) (g : G)
    (w : Free G) : extension c φ b (η g • w) = extension c φ b w := by
  have he : err c (η g • w) = η g • err c w + rel c g (c.f w).val := by
    apply Subtype.ext
    simp only [err,rel,Submodule.coe_add,Submodule.coe_smul_of_tower,map_smul,smul_sub,
      RingHom.mem_ker.mp (c.f w).property,zero_smul,zero_add]
    abel
  change val c φ (err c (η g • w)) + lin b (c.f (η g • w)).val =
    val c φ (err c w) + lin b (c.f w).val
  rw [he,map_add,val_translate,val_rel c φ b h,map_smul,Submodule.coe_smul_of_tower,
    RingHom.mem_ker.mp (c.f w).property,zero_mul,zero_add]
  change _ + lin b (η g * (c.f w).val) = _
  abel

theorem fixed_functional (F : Free G →ₗ[F₂] F₂)
    (h : ∀ g : G, ∀ w, F (η g • w) = F w)
    (x : GroupRing G) (w : Free G) : F (x • w) = augmentation G x * F w := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [h,aug_of,one_mul]
  | add a b ha hb => rw [add_smul,map_add,ha,hb,map_add,add_mul]
  | smul r a ha => rw [smul_assoc,map_smul,ha,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem detects (φ : Dual F₂ (V c)) (h : Coboundary (obstruction c φ)) : φ = 0 := by
  obtain ⟨b,hb⟩ := h
  let F := extension c φ b
  have hz' (x : Free G) (hx : x ∈ layer (aug G) (generators G)) : F x = 0 := by
    refine smul_induction_on hx ?_ ?_
    · intro a ha w _
      rw [fixed_functional F (extension_translate c φ b hb),RingHom.mem_ker.mp ha,zero_mul]
    · intro a b ha hb; rw [map_add,ha,hb,add_zero]
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (augPart G (K c)).mkQ_surjective v
  have hw : c.f w.val = 0 := LinearMap.mem_ker.mp w.property
  have he : err c w.val = w := by
    apply Subtype.ext
    change w.val - tau c (c.f w.val).val = w.val
    rw [hw, Submodule.coe_zero,map_zero,sub_zero]
  have hh := hz' w.val (c.minimal w.property)
  change val c φ (err c w.val) + lin b (c.f w.val).val = 0 at hh
  rw [he,hw,Submodule.coe_zero,map_zero,add_zero] at hh
  exact hh


theorem rank_le [Finite G] {n : ℕ} (h : CentralBound G n) : relations c ≤ n := by
  have := finite_groupRing (G := G)
  have : Finite (V c) := Finite.of_surjective _ (augPart G (K c)).mkQ_surjective
  have : Finite (Dual F₂ (V c)) :=
    Finite.of_injective (fun f : Dual F₂ (V c) => ⇑f) DFunLike.coe_injective
  have hi : ∀ φ ψ, Coboundary (obstruction c φ - obstruction c ψ) → φ = ψ := by
    intro φ ψ he
    exact sub_eq_zero.mp (detects c (φ-ψ) he)
  have hh := h _ (obstruction c) (cycle c) hi
  rw [Module.natCard_eq_pow_finrank (K := F₂) (V := Dual F₂ (V c)), Subspace.dual_finrank_eq,
    show Nat.card F₂ = 2 by rw [Nat.card_eq_fintype_card,ZMod.card]] at hh
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh

end Rel
end Density.GS
