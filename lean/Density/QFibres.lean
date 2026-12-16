import Density.QResidue

open NumberField Module Finset
open scoped NumberField Classical
noncomputable section
namespace Density.Quat

variable {E : Type} [Field E] {b α : 𝓞 E}

def up (v : Reduced b α) : Order b := (onto_reduced b α v).choose

theorem reduce_up (v : Reduced b α) : reduceAt b α (up v) = v :=
  (onto_reduced b α v).choose_spec

theorem modNorm_zero (α : 𝓞 E) : modNorm α α = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem reduce_mul (z : Order b) :
    reduceAt b α (algebraMap (𝓞 E) (Order b) α * z) = 0 := by
  rw [map_mul]
  have he : reduceAt b α (algebraMap (𝓞 E) (Order b) α) =
      algebraMap _ (Reduced b α) (modNorm α α) := by
    exact QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
  rw [he,modNorm_zero,map_zero,zero_mul]

def errorTerm (x : Order b) (u : Reduced b α) : Order b :=
  (principal_kernel α (x*up u - up (reduceAt b α x*u)) (by
    change reduceAt b α _ = _
    rw [map_sub,map_mul,reduce_up,reduce_up,sub_self])).choose

theorem errorTerm_eq (x : Order b) (u : Reduced b α) :
    x*up u - up (reduceAt b α x*u) =
      algebraMap (𝓞 E) (Order b) α * errorTerm x u :=
  (principal_kernel α (x*up u - up (reduceAt b α x*u)) (by
    change reduceAt b α _ = _
    rw [map_sub,map_mul,reduce_up,reduce_up,sub_self])).choose_spec

def place (x : Order b) (u : Reduced b α) : Order b ⧸ LinearMap.range (leftZ x) :=
  Submodule.Quotient.mk (errorTerm x u)

theorem fibre_inj {x : Order b} (hx : nrd x = α) (ha : α ≠ 0)
    {u v : Reduced b α} (he : reduceAt b α x*u = reduceAt b α x*v)
    (hp : place x u = place x v) : u = v := by
  unfold place at hp
  obtain ⟨z,hz⟩ := (Submodule.Quotient.eq _).mp hp
  change x*z = errorTerm x u - errorTerm x v at hz
  have h : up u - up v = algebraMap (𝓞 E) (Order b) α * z := by
    apply left_inj (hx.trans_ne ha)
    change x * (up u - up v) = x * (algebraMap (𝓞 E) (Order b) α * z)
    rw [← mul_assoc,← Algebra.commutes, mul_assoc,hz,mul_sub,mul_sub,
      ← errorTerm_eq,← errorTerm_eq,he,sub_sub_sub_cancel_right]
  have ht := congrArg (reduceAt b α) h
  rw [map_sub,reduce_up,reduce_up,reduce_mul] at ht
  exact sub_eq_zero.mp ht

abbrev Zeros {R : Type} [CommRing R] (a c : R) := {y : Q a c // nrd y = 0}

variable [NumberField E]

theorem reduced_finite (b : 𝓞 E) (ha : α ≠ 0) : Finite (Reduced b α) := by
  let : Finite (𝓞 E ⧸ Ideal.span {α}) := (Ideal.absNorm_ne_zero_iff _).mp
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp ha))
  exact Finite.of_injective _ (QuaternionAlgebra.equivTuple _ _ _).injective

/-- Each pair consisting of a representative and a unit residue is encoded
by a zero of the norm and an error class modulo the left multiplication image. -/
theorem orbit_count {t : Finset (Order b)} (ht : RepresentsNorm t α)
    (hs : Separated t) (ha : α ≠ 0) :
    t.card * Nat.card (Reduced b α)ˣ ≤
      Nat.card (Zeros (modNorm α (-1)) (modNorm α b)) * (Ideal.span {α}).absNorm ^ 2 := by
  let : Finite (Reduced b α) := reduced_finite b ha
  let D := (Ideal.span {α}).absNorm
  have hd : D ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp ha)
  have he (x : t) : Nat.card (Order b ⧸ LinearMap.range (leftZ x.val)) = D^2 := by
    have hx := ht.1 x x.property
    rw [quotient_card (hx.trans_ne ha),hx]
  let key (x : t) : (Order b ⧸ LinearMap.range (leftZ x.val)) ≃ Fin (D^2) :=
    let := Nat.finite_of_card_ne_zero ((he x).trans_ne (pow_ne_zero _ hd))
    Finite.equivFinOfCardEq (he x)
  let T := Zeros (modNorm α (-1)) (modNorm α b)
  let enc : (↥t × (Reduced b α)ˣ) → T × Fin (D^2) := fun ⟨x,u⟩ =>
    (⟨reduceAt b α x.val * u.val,by
      rw [nrd_mul,reduceAt,nrd_change,ht.1 x x.property,modNorm_zero,zero_mul]⟩,
      key x (place x.val u.val))
  have hinj : Function.Injective enc := by
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    have hr := congrArg Subtype.val (congrArg Prod.fst h)
    have hx := ht.1 x x.property
    obtain ⟨w,hw⟩ := meet_units hx (ht.1 y y.property) ha (u := u) (v := v) hr
    have hxy : x = y := Subtype.ext (hs _ x.property _ y.property w hw)
    subst y
    have hu : u = v := Units.ext (fibre_inj hx ha hr ((key x).injective (congrArg Prod.snd h)))
    rw [hu]
  have ht' : Nat.card ↥t = t.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  simpa only [Nat.card_prod,Nat.card_fin,ht'] using
    Nat.card_le_card_of_injective enc hinj

end Density.Quat
