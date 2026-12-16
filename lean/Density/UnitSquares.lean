import Density.UnitIndex
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Data.ZMod.Basic

noncomputable section
open NumberField NumberField.Units Subgroup
open scoped NumberField
namespace Density.Norms

theorem free_sq (r : ℕ) : (sq (Multiplicative (Fin r → ℤ))).index = 2^r := by
  let p : Multiplicative (Fin r → ℤ) →* Multiplicative (Fin r → ZMod 2) :=
    AddMonoidHom.toMultiplicative
      { toFun := fun z i => (z i : ZMod 2)
        map_zero' := by ext; simp
        map_add' := by intros; ext; simp }
  have hp : Function.Surjective p := by
    intro x
    choose f hf using fun i => ZMod.intCast_surjective (x.toAdd i)
    exact ⟨Multiplicative.ofAdd f,Multiplicative.toAdd.injective (funext hf)⟩
  have hk : p.ker = sq (Multiplicative (Fin r → ℤ)) := by
    ext x
    rw [MonoidHom.mem_ker,mem_sq]
    constructor
    · intro h
      have he (i : Fin r) : Even (x.toAdd i) := by
        have hh : (↑(x.toAdd i) : ZMod 2) = 0 := congrFun (congrArg Multiplicative.toAdd h) i
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
        exact even_iff_two_dvd.mpr (by simpa using hh)
      choose a ha using he
      refine ⟨Multiplicative.ofAdd a,?_⟩
      rw [pow_two]
      exact Multiplicative.toAdd.injective (funext fun i => (ha i).symm)
    · rintro ⟨y,rfl⟩
      rw [pow_two,map_mul]
      apply Multiplicative.toAdd.injective
      funext i
      change (y.toAdd i : ZMod 2) + (y.toAdd i : ZMod 2) = 0
      rw [← two_mul,show (2:ZMod 2) = 0 by decide,zero_mul]
  rw [← hk,index_ker,p.range_eq_top_of_surjective hp,card_top]
  change Nat.card (Fin r → ZMod 2) = _
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card]

theorem square_map {A B : Type} [CommGroup A] [CommGroup B] {f : A →* B}
    (h : Function.Surjective f) : (sq A).map f = sq B := by
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨f x,(map_pow f x 2).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨a,rfl⟩ := h x
    exact ⟨a^2,⟨a,rfl⟩,map_pow f a 2⟩

variable (K : Type) [Field K] [NumberField K]

omit [NumberField K] in
theorem unit_sign {x : (𝓞 K)ˣ} (hx : x^2 = 1) : x = 1 ∨ x = -1 := by
  have he : (x:𝓞 K)^2 = 1 := by simpa using congrArg Units.val hx
  exact (sq_eq_one_iff.mp he).imp Units.ext Units.ext

theorem two_signs : Nat.card (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).ker = 2 := by
  rw [Nat.card_eq_two_iff' 1]
  have hn : (-1:(𝓞 K)ˣ) ≠ 1 := by
    intro h
    have hh : (-1:𝓞 K) = 1 := congrArg Units.val h
    exact two_ne_zero (α := 𝓞 K) (by
      rw [show (2:𝓞 K) = 1+1 by norm_num,← neg_eq_iff_add_eq_zero]; exact hh)
  refine ⟨⟨-1,show (-1:(𝓞 K)ˣ)^2 = 1 by simp⟩,fun h => hn (congrArg Subtype.val h),?_⟩
  exact fun y hy => Subtype.ext ((unit_sign K y.prop).resolve_left (fun he => hy (Subtype.ext he)))

theorem torsion_index : (sq (torsion K)).index = 2 := by
  unfold sq
  rw [index_range]
  refine Eq.trans ?_ (two_signs K)
  let f : (powMonoidHom 2 : (torsion K) →* (torsion K)).ker →
      (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).ker :=
    fun x => ⟨x.val.val,congrArg Subtype.val (show x.val^2 = 1 from x.prop)⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro x y h
    have h' : (f x).val = (f y).val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  · intro x
    have hx : x.val ∈ torsion K := (CommGroup.mem_torsion _).mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,x.prop⟩)
    exact ⟨⟨⟨_,hx⟩,Subtype.ext (show x.val^2 = 1 from x.prop)⟩,rfl⟩

theorem square_index [IsTotallyReal K] : (sq (𝓞 K)ˣ).index = 2^Module.finrank ℚ K := by
  let : Module ℤ (Additive ((𝓞 K)ˣ ⧸ torsion K)) := AddCommGroup.toIntModule (Additive ((𝓞 K)ˣ ⧸ torsion K))
  let e := AddEquiv.toMultiplicativeRight (basisModTorsion K).equivFun.toAddEquiv
  let p := e.toMonoidHom.comp (QuotientGroup.mk' (torsion K))
  have hp : Function.Surjective p := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have he : (torsion K).subtype.range = p.ker := by
    rw [range_subtype,show p.ker = _ from MonoidHom.ker_comp_of_injective
      (QuotientGroup.mk' (torsion K)) e.toMonoidHom e.injective,QuotientGroup.ker_mk']
  have ht : (sq (𝓞 K)ˣ).comap (torsion K).subtype = sq (torsion K) := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      change y^2 = x.val at hy
      have h : y^2 ∈ torsion K := hy.symm ▸ x.prop
      have h' : y ∈ torsion K := (CommGroup.mem_torsion _).mpr
        (((CommGroup.mem_torsion _).mp h).of_pow (by decide : 2 ≠ 0))
      exact ⟨⟨y,h'⟩,Subtype.ext hy⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,rfl⟩
  rw [index_exact _ (torsion K).subtype p hp he,ht,torsion_index,square_map hp,free_sq,
    mul_comm,← pow_succ,NumberField.Units.rank,IsTotallyReal.finrank]
  have := Fintype.card_pos (α := InfinitePlace K)
  rw [Nat.sub_add_cancel this,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero,add_zero]

end Density.Norms
