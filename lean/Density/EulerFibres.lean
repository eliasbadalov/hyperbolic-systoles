import Density.EulerLimit
import Density.LPole

open NumberField Module Filter Finset UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors Topology Classical
noncomputable section
namespace Density.Norms

variable {K : Type} [Field K] [NumberField K]
variable {M : Type} [Field M] [NumberField M] [Algebra K M]

def upstairs {P : Pr K} (Q : P.asIdeal.primesOver (𝓞 M)) : Pr M :=
  ⟨Q.val,Q.prop.1,Ideal.IsMaximal.ne_bot_of_isIntegral_int Q.val⟩

def bundle (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M] :
    (Σ P : Pr K, P.asIdeal.primesOver (𝓞 M)) ≃ Pr M :=
  Equiv.ofBijective (fun x => upstairs x.2) (by
    constructor
    · rintro ⟨p,P⟩ ⟨q,Q⟩ he
      have hh : P.val = Q.val := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal he
      have hp : p = q := by
        ext : 1
        rw [Ideal.over_def P.val p.asIdeal,Ideal.over_def Q.val q.asIdeal,hh]
      subst q
      exact congrArg (Sigma.mk p) (Subtype.ext hh)
    intro Q
    let p : Pr K := ⟨Q.asIdeal.under (𝓞 K),inferInstance,Ideal.under_ne_bot _ Q.ne_bot⟩
    exact ⟨⟨p,Ideal.primesOver.mk p.asIdeal Q.asIdeal⟩,rfl⟩)

def overFactor (M : Type) [Field M] [NumberField M] [Algebra K M] (s : ℝ) (P : Pr K) :=
  ∏ Q : P.asIdeal.primesOver (𝓞 M), ep (wt s) (upstairs Q)

theorem over_prod {s : ℝ} (hs : 1 < s) :
    HasProd (overFactor (K := K) M s) (z M s) := by
  have h := (bundle K M).hasProd_iff.mpr (euler_prod (summable_wt (K := M) hs))
  exact h.sigma (fun P => hasProd_fintype _)

def inertia (M : Type) [Field M] [NumberField M] [Algebra K M] (P : Pr K) :=
  P.asIdeal.inertiaDegIn (𝓞 M)

theorem over_value [IsGalois K M] (s : ℝ) (P : Pr K) :
    overFactor M s P =
      ((1 - wt s (pid P) ^ inertia M P)⁻¹) ^ Fintype.card (P.asIdeal.primesOver (𝓞 M)) := by
  have he (Q : P.asIdeal.primesOver (𝓞 M)) :
      wt s (pid (upstairs Q)) = wt s (pid P) ^ inertia M P := by
    change w s Q.val.absNorm = (w s P.asIdeal.absNorm) ^ inertia M P
    rw [← Ideal.absNorm_pow_inertiaDeg P.asIdeal Q.val,map_pow,
      ← Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal Q.val (M ≃ₐ[K] M)]
    rfl
  unfold overFactor ep
  simp only [he,prod_const,card_univ]

theorem over_count [IsGalois K M] (hd : finrank K M = 2)
    (hu : differentIdeal (𝓞 K) (𝓞 M) = ⊤) (P : Pr K) :
    Fintype.card (P.asIdeal.primesOver (𝓞 M)) * inertia M P = 2 := by
  have he (Q : P.asIdeal.primesOver (𝓞 M)) :
      Q.val.ramificationIdx (𝓞 K) * Q.val.inertiaDeg (𝓞 K) = inertia M P := by
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal Q.val (M ≃ₐ[K] M)]
    have hr : Q.val.ramificationIdx (𝓞 K) = 1 := by
      rw [Ideal.ramificationIdx_eq_one_iff,← not_dvd_differentIdeal_iff,hu,Ideal.dvd_iff_le]
      exact fun h => Q.prop.1.ne_top (top_unique h)
    rw [hr,one_mul]
    rfl
  have h := Ideal.sum_ramification_inertia_eq_card P.asIdeal (𝓞 M) (G := M ≃ₐ[K] M)
  rw [IsGalois.card_aut_eq_finrank,hd] at h
  simpa only [he,sum_const,card_univ,smul_eq_mul] using h

end Density.Norms
