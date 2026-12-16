import Transfer.Length
import Transfer.Allocation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

open Real Filter
namespace Transfer

/-- A component large enough to contain the two centers for the
last chain, with a lower bound on its genuine systole. -/
def Piece (g : ℕ) (T : ℝ) (h : ℕ) : Prop :=
  2 ≤ h ∧ exp (14 / 15 * log g) ≤ (h:ℝ) - 1 ∧
  ∃ X : Density.Surface h, T ≤ Density.sys X

/-- At a single target g, a common multiple B of the arithmetic
indices can be shared across a list of levels with coprime cofactors.
The second family accounts for all remaining handles. -/
structure Supply (g : ℕ) (T : ℝ) where
  P : ℕ
  B : ℕ
  M : ℕ
  m : ℕ
  k : ℕ
  pos : 0 < P
  base : 0 < B
  capacity : B ≤ P^k
  u : Fin (m+1) → ℕ
  last : u (Fin.last m) = 1
  coprime : ∀ i, Nat.Coprime (u i) P
  cost : m+1 + k*P + B * (2 * P * (∑ i, P^i.val * u i) + M * (k * (2*P))) ≤ g
  main : ∀ (i : Fin (m+1)) (a : ℕ), 0 < a → Piece g T (a * (B * (P^i.val * u i)) + 1)
  plain : Piece g T (B*M+1)
  doubled : ∀ i : Fin k, Piece g T (2*(B*M) + P^i.val + 1)

theorem Supply.pieces {g : ℕ} {T : ℝ} (S : Supply g T) :
    ∃ (n : ℕ) (h : Fin n → ℕ), 0 < n ∧ (∑ i, h i) = g ∧ ∀ i, Piece g T (h i) := by
  obtain ⟨a,b,ha,_,he⟩ := allocate S.pos S.base S.capacity S.u S.last S.coprime S.cost
  let Row (i : Fin S.k) := Fin (b i) ⊕ Fin (S.P-b i)
  let I := Fin (S.m+1) ⊕ (Σ i : Fin S.k, Row i)
  let h : I → ℕ := Sum.elim (fun i => a i * (S.B * (S.P^i.val * S.u i)) + 1)
    (fun p => Sum.elim (fun _ => 2*(S.B*S.M) + S.P^p.1.val + 1)
      (fun _ => S.B*S.M+1) p.2)
  have hi : ∀ i, Piece g T (h i) := by
    rintro (i | ⟨i, j⟩)
    · exact S.main i (a i) (ha i)
    · cases j
      · exact S.doubled i
      · exact S.plain
  have hs : (∑ i, h i) = g := by
    refine Eq.trans ?_ he.symm
    simp [h, I, Row, Fintype.sum_sum_type, Fintype.sum_sigma]
  let e := (Fintype.equivFin I).symm
  have : Nonempty I := ⟨Sum.inl 0⟩
  exact ⟨Fintype.card I, h ∘ e, Fintype.card_pos, (e.sum_comp h).trans hs, fun i => hi (e i)⟩

/-- Chain sewing with actual marked component surfaces, a strict
embedded-collar inequality and a quantitative area reserve. -/
def ChainSewing : Prop :=
  ∀ (g n : ℕ) (h : Fin n → ℕ) (L : ℝ), 0 < n → (∑ i, h i) = g → 0 < L →
    2 * cutRadius (2 * L) + L / 2 ≤ (7 / 10 : ℝ) * log g →
    (∀ i, 2 ≤ h i) → (∀ i, exp (14 / 15 * log g) ≤ (h i : ℝ) - 1) →
    ∀ X : ∀ i, Density.Surface (h i),
    (∀ i, 2 * (cutRadius (2 * L) + L / 2) < Density.sys (X i)) →
    ∃ Y : Density.Surface g, L ≤ Density.sys Y

theorem gain_of_supply (sew : ChainSewing) {δ ε : ℝ}
    (hd : 0 ≤ δ) (hlt : δ < ε) (he : ε ≤ 1 / 30)
    (supply : ∀ᶠ g : ℕ in atTop, Nonempty (Supply g ((4 / 3 + ε) * log g))) :
    AllGenusGain δ := by
  filter_upwards [supply,length_budget hd hlt he,eventually_ge_atTop 2] with g hs hl hg
  obtain ⟨S⟩ := hs
  obtain ⟨n,h,hn,hsum,hp⟩ := S.pieces
  obtain ⟨L,hL,hstrict,hc,hs⟩ := hl
  choose X hx using fun i => (hp i).2.2
  obtain ⟨Y,hy⟩ := sew g n h L hn hsum hL hs (fun i => (hp i).1)
    (fun i => (hp i).2.1) X (fun i => hc.trans_le (hx i))
  exact ⟨hg,Y,hstrict.trans_le hy⟩

end Transfer
