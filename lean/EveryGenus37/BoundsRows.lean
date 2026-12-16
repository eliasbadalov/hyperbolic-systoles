import EveryGenus37.BoundsPartition
import EveryGenus37.BoundsWeights
import EveryGenus37.BoundsRoot

/-! From split residue maps and box volume to one field integer with
enough disjoint signed pairs for the anchor and all deletions. -/
noncomputable section
namespace EveryGenus37.Bounds
open Density.Box NumberField Module Finset
open scoped NumberField Classical

def RingBounds (A : Type) [CommRing A] [Fintype A] : Prop :=
  ∃ (m Q : ℝ) (i : A), 0 < m ∧ m ≤ 2 ^ 108 ∧ 2 ^ 32 ≤ Q ∧
    (Fintype.card A : ℝ) = m ^ 2 ∧ (badSet A).card * Q ≤ Fintype.card A ∧
    i ^ 2 = -1 ∧ (2 : A) ≠ 0

theorem ring_bounds {F : Type} [Field F] [NumberField F] (P : Ideal (𝓞 F)) [P.IsMaximal]
    {p e : ℕ} (hp : p.Prime) (hn : P.absNorm = p ^ 2) (h2 : (2 : 𝓞 F) ∉ P)
    (hl : 2 ^ 16 ≤ p) (hu : p ≤ 2 ^ 27) (he : 1 ≤ e) (he' : e ≤ 2)
    [Fintype (𝓞 F ⧸ P ^ (2 * e))] :
    RingBounds (𝓞 F ⧸ P ^ (2 * e)) := by
  have hk : 0 < 2 * e := by omega
  obtain ⟨h2',i,hi⟩ := local_iota P hp hn h2 hk
  let : Finite (𝓞 F ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (hn ▸ pow_ne_zero 2 hp.ne_zero)
  let _ := Fintype.ofFinite (𝓞 F ⧸ P)
  have hc : Fintype.card (𝓞 F ⧸ P) = p ^ 2 := Nat.card_eq_fintype_card.symm.trans hn
  have hv : Fintype.card (𝓞 F ⧸ P ^ (2 * e)) = (p ^ 2) ^ (2 * e) := by
    rw [← Nat.card_eq_fintype_card]
    change (P ^ (2 * e)).absNorm = _
    rw [map_pow, hn]
  have hm : (p ^ 2) ^ e ≤ 2 ^ 108 := by
    calc
      _ ≤ ((2 ^ 27 : ℕ) ^ 2) ^ 2 := by gcongr; norm_num
      _ = _ := by norm_num
  have hQ : 2 ^ 32 ≤ p ^ 2 := by
    exact (show 2 ^ 32 = ((2 ^ 16 : ℕ) ^ 2) by norm_num).le.trans (Nat.pow_le_pow_left hl _)
  refine ⟨((p ^ 2) ^ e : ℕ), (p ^ 2 : ℕ), i,
    by exact_mod_cast (pow_pos (pow_pos hp.pos 2) e),
    by exact_mod_cast hm, by exact_mod_cast hQ, ?_, ?_, hi, h2'⟩
  · rw [hv,Nat.mul_comm 2 e,pow_mul]
    push_cast
    rfl
  · rw [← hc]
    exact_mod_cast nonunit_power P hk

theorem retained {R : Type} [Fintype R] {n r : ℕ} {t : ℝ}
    (p : R → ℕ) (cap : ∀ j, 2 * p j ≤ r)
    (good : ∀ d : ℕ, d ≤ n / 4 → pairs n t ≤ (∑ j, p j) - d)
    (keep : Finset R) (drop : 2 * (keepᶜ.card * r) ≤ n) :
    ∃ f : Fin (pairs n t) → (Σ j : keep, Fin (p j)), Function.Injective f := by
  have h := sum_le_sum (s := keepᶜ) (fun j _ => cap j)
  rw [← mul_sum, sum_const, smul_eq_mul] at h
  have le : (∑ j ∈ keepᶜ, p j) ≤ n / 4 := by omega
  have a := good _ le
  rw [← sum_add_sum_compl keep p, Nat.add_sub_cancel] at a
  exact trim_pairs p keep a

theorem sample_rows {E R I : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Fintype R] [Nonempty R] [Fintype I] (A : R → Type)
    [∀ j, CommRing (A j)] [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {t δ : ℝ} (c w : Place E → ℝ) (hw : ∀ i, 0 < w i) (hd : 0 < δ)
    (hn : 7 ≤ finrank ℚ E) (J : Ideal (𝓞 E)) (hj : spaced w J)
    (hr : Fintype.card I = 2 ^ 240)
    (slots : 2 * (Fintype.card R * Fintype.card I) = finrank ℚ E * count t)
    (spec : ∀ j, RingBounds (A j))
    (σ : ∀ j, I → 𝓞 E →+* A j) (surj : ∀ j k, Function.Surjective (σ j k))
    (cop : ∀ j k, IsCoprime J (RingHom.ker (σ j k)))
    (disj : ∀ j, Pairwise fun k l => IsCoprime (RingHom.ker (σ j k)) (RingHom.ker (σ j l)))
    (one : ∀ j k, spaced w (J * RingHom.ker (σ j k)))
    (two : ∀ j k l, k ≠ l →
      spaced w (J * (RingHom.ker (σ j k) * RingHom.ker (σ j l)))) :
    ∃ (z : 𝓞 E) (p : R → ℕ) (i : ∀ j, A j) (f : ∀ j, Fin (p j) → Bool → I),
      inBox c w δ z ∧ z - 1 ∈ J ∧
      (∀ j, i j ^ 2 = -1) ∧
      (∀ j a b d e, f j a d = f j b e → a = b ∧ d = e) ∧
      (∀ j a d, IsUnit (σ j (f j a d) z)) ∧
      (∀ j a, σ j (f j a false) z = i j * σ j (f j a true) z ∨
        σ j (f j a false) z = -(i j * σ j (f j a true) z)) ∧
      ∀ keep : Finset R, 2 * (keepᶜ.card * Fintype.card I) ≤ finrank ℚ E →
        ∃ g : Fin (pairs (finrank ℚ E) t) → (Σ j : keep, Fin (p j)), Function.Injective g := by
  obtain ⟨T,v,support,total,all⟩ := conditioned_sample c w hw hd hn J hj
  have hv (s : T) := (support s).2.1
  unfold RingBounds at spec
  choose m Q i hm hm' hq card nb hi h2 using spec
  let u (j : R) (k : I) (s : T) := σ j k s.val
  let h (j : R) := orbitHit (i j) (u j)
  let countRow (j : R) := matched (h j)
  have cost (j : R) :
      avg v (fun s => (Fintype.card I : ℝ) - 2 * countRow j s) <
        Fintype.card I * (1 / 1000 : ℝ) := by
    obtain ⟨a,b⟩ := split_slot_tests all (σ j) (surj j) (cop j) (disj j) (one j) (two j)
    exact row_bound hv total (by exact_mod_cast hr) (hm j) (hm' j) (hq j) (card j)
      (nb j) (hi j) (h2 j) a b
  obtain ⟨s,hs,good⟩ := select_sample hv total countRow slots cost
  choose f inj unit sign using fun j => row_maps (hi j) (h2 j) (u j) s
  have cap (j : R) : 2 * countRow j s ≤ Fintype.card I := by
    apply enough_pairs
    intro o p k b d h₁ h₂
    exact side_unique (hi j) (h2 j) (of_decide_eq_true h₁) (of_decide_eq_true h₂)
  exact ⟨s.val,fun j => countRow j s,i,f,(support s).1,(support s).2.2 hs,
    hi,inj,unit,sign,retained _ cap good⟩

end EveryGenus37.Bounds
