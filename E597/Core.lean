module

public import E597.Basic

/-!
# The combinatorial core: under `MA_{ℵ₁}` a `K_{ω,ω}`-free graph on `ω₁·ω` has an
independent set that is uncountable in every block.
-/

@[expose] public section

open Set Cardinal Ordinal
open scoped Cardinal Ordinal

namespace E597

variable (G : SimpleGraph V)

/-- A finite set of vertices is independent. -/
def Indep (s : Finset V) : Prop := ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y

/-- Conditions: finite independent subsets of `Y`, ordered by reverse inclusion. -/
def Cond (Y : Set V) : Type := {s : Finset V // (↑s ⊆ Y) ∧ Indep G s}

instance (Y : Set V) : Preorder (Cond G Y) where
  le p q := q.1 ⊆ p.1
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ hpq hqr := hqr.trans hpq

variable {G}

theorem adj_of_incompat {Y : Set V} {p q : Cond G Y} (h : ¬ ∃ r, r ≤ p ∧ r ≤ q) :
    ∃ x ∈ p.1, ∃ y ∈ q.1, G.Adj x y := by
  classical
  by_contra! hc
  apply h
  refine ⟨⟨p.1 ∪ q.1, ?_, ?_⟩, Finset.subset_union_left, Finset.subset_union_right⟩
  · rw [Finset.coe_union]; exact union_subset p.2.1 q.2.1
  · intro x hx y hy
    rw [Finset.mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact p.2.2 x hx y hy
    · exact hc x hx y hy
    · exact fun e => hc y hy x hx e.symm
    · exact q.2.2 x hx y hy

theorem kfree_absurd (hK : KFree G) {A B : Set W} (hA : A.Infinite) (hB : B.Infinite)
    (f g : W → V) (hf : InjOn f A) (hg : InjOn g B)
    (h : ∀ a ∈ A, ∀ b ∈ B, G.Adj (f a) (g b)) : False :=
  hK ⟨f '' A, g '' B, hA.image hf, hB.image hg, by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact h a ha b hb⟩

/-- Enumerate finite sets of a fixed size `k` by slots `Fin k`. -/
theorem enum (p : W → Finset V) (k : ℕ) (S : Set W) (hk : ∀ ξ ∈ S, (p ξ).card = k) :
    ∃ v : Fin k → W → V, ∀ ξ ∈ S, (∀ i, v i ξ ∈ p ξ) ∧ ∀ x ∈ p ξ, ∃ i, v i ξ = x := by
  classical
  refine ⟨fun i ξ => if h : (p ξ).card = k then (((p ξ).equivFinOfCardEq h).symm i).1
    else (0, Classical.arbitrary W), fun ξ hξ => ⟨fun i => ?_, fun x hx => ?_⟩⟩
  · dsimp only; rw [dif_pos (hk ξ hξ)]; exact (((p ξ).equivFinOfCardEq _).symm i).2
  · refine ⟨(p ξ).equivFinOfCardEq (hk ξ hξ) ⟨x, hx⟩, ?_⟩
    dsimp only; rw [dif_pos (hk ξ hξ)]; simp

/-- Thin an uncountable family of finite sets to one of constant size, enumerated by slots
that are each constant or injective. -/
theorem slots (p : W → Finset V) :
    ∃ k : ℕ, ∃ v : Fin k → W → V, ∃ S : Set W, ¬ S.Countable ∧
      (∀ ξ ∈ S, (∀ i, v i ξ ∈ p ξ) ∧ ∀ x ∈ p ξ, ∃ i, v i ξ = x) ∧ ∀ i, SlotOK (v i) S := by
  obtain ⟨S1, -, hS1, hc⟩ := refine_const not_countable_univ (fun ξ => (p ξ).card)
  obtain ⟨ξ0, hξ0, -⟩ := exists_two hS1
  obtain ⟨v, hv⟩ := enum p (p ξ0).card S1 fun ξ hξ => hc ξ hξ ξ0 hξ0
  obtain ⟨S2, h2, hS2, hok⟩ := refine_all _ hS1 v
  exact ⟨_, v, S2, hS2, fun ξ hξ => hv ξ (h2 hξ), hok⟩

/-- Lemma 1: the poset of finite independent sets is ccc. -/
theorem ccc (hBH : BHCross) (hK : KFree G) (Y : Set V) : CCC (Cond G Y) := by
  classical
  intro A hA
  by_contra hAc
  obtain ⟨emb⟩ := exists_embedding hAc
  let p : W → Cond G Y := fun ξ => (emb ξ).1
  have pinj : Function.Injective p := fun a b h => emb.injective (Subtype.ext h)
  obtain ⟨k, v, S, hS, hv, hok⟩ := slots (fun ξ => (p ξ).1)
  have edge : ∀ ξ ∈ S, ∀ η ∈ S, ξ ≠ η → ∃ ij : Fin k × Fin k, G.Adj (v ij.1 ξ) (v ij.2 η) := by
    intro ξ hξ η hη hne
    obtain ⟨x, hx, y, hy, hxy⟩ := adj_of_incompat
      (hA (emb ξ).2 (emb η).2 fun e => hne (pinj (by simp [p, e])))
    obtain ⟨i, rfl⟩ := (hv ξ hξ).2 x hx
    obtain ⟨j, rfl⟩ := (hv η hη).2 y hy
    exact ⟨(i, j), hxy⟩
  let c : W → W → Option (Fin k × Fin k) := fun ξ η =>
    if h : ξ ∈ S ∧ η ∈ S ∧ ξ ≠ η then some (Classical.choose (edge ξ h.1 η h.2.1 h.2.2)) else none
  obtain ⟨o, A', B', hA', hB', hAi, hBi, hab⟩ := hBH S hS _ c
  obtain ⟨a0, ha0⟩ := hAi.nonempty
  obtain ⟨b0, hb0⟩ := hBi.nonempty
  have hcond (a b : W) (ha : a ∈ A') (hb : b ∈ B') : a ∈ S ∧ b ∈ S ∧ a ≠ b :=
    ⟨hA' ha, hB' hb, (hab a ha b hb).1.ne⟩
  set ij := Classical.choose (edge a0 (hA' ha0) b0 (hB' hb0) (hab a0 ha0 b0 hb0).1.ne) with hij
  have ho : o = some ij := by
    rw [← (hab a0 ha0 b0 hb0).2]; simp only [c, dif_pos (hcond a0 b0 ha0 hb0)]; rfl
  have adj : ∀ a ∈ A', ∀ b ∈ B', G.Adj (v ij.1 a) (v ij.2 b) := by
    intro a ha b hb
    have hc := (hab a ha b hb).2
    simp only [c, dif_pos (hcond a b ha hb), ho, Option.some.injEq] at hc
    rw [← hc]
    exact Classical.choose_spec (edge a (hA' ha) b (hB' hb) (hab a ha b hb).1.ne)
  have indep (ξ : W) (hξ : ξ ∈ S) (i j : Fin k) : ¬ G.Adj (v i ξ) (v j ξ) :=
    (p ξ).2.2 _ ((hv ξ hξ).1 i) _ ((hv ξ hξ).1 j)
  have inj1 : InjOn (v ij.1) S := (hok ij.1).resolve_left fun hc =>
    indep b0 (hB' hb0) ij.1 ij.2 (hc a0 (hA' ha0) b0 (hB' hb0) ▸ adj a0 ha0 b0 hb0)
  have inj2 : InjOn (v ij.2) S := (hok ij.2).resolve_left fun hc =>
    indep a0 (hA' ha0) ij.1 ij.2 ((hc a0 (hA' ha0) b0 (hB' hb0)).symm ▸ adj a0 ha0 b0 hb0)
  exact kfree_absurd hK hAi hBi _ _ (inj1.mono hA') (inj2.mono hB') adj

variable (G) in
/-- `q` dominates block `n`: only countably many vertices of block `n` avoid `N(q)`. -/
def Dom (n : ℕ) (q : Finset V) : Prop := {b : W | ¬ ∃ x ∈ q, G.Adj x (n, b)}.Countable

variable (G) in
def MinDom (n : ℕ) (q : Finset V) : Prop := Dom G n q ∧ ∀ q' ⊂ q, ¬ Dom G n q'

theorem exists_minDom {n : ℕ} (p : Finset V) (hp : Dom G n p) : ∃ q ⊆ p, MinDom G n q := by
  induction p using Finset.strongInduction with
  | H p ih =>
    by_cases h : ∃ q' ⊂ p, Dom G n q'
    · obtain ⟨q', hq', hd⟩ := h
      obtain ⟨q, hq, hm⟩ := ih q' hq' hd
      exact ⟨q, hq.trans hq'.subset, hm⟩
    · push Not at h
      exact ⟨p, subset_rfl, hp, h⟩

/-- Lemma 2: there are only countably many minimal dominating sets for each block. -/
theorem minDom_countable (hBH : BHCross) (hK : KFree G) (n : ℕ) :
    {q | MinDom G n q}.Countable := by
  classical
  by_contra hMc
  obtain ⟨emb⟩ := exists_embedding hMc
  let q : W → Finset V := fun ξ => (emb ξ).1
  have qinj : Function.Injective q := fun a b h => emb.injective (Subtype.ext h)
  have qmin (ξ : W) : MinDom G n (q ξ) := (emb ξ).2
  obtain ⟨k, v, S, hS, hv, hok⟩ := slots q
  obtain ⟨ξ0, hξ0, -⟩ := exists_two hS
  let r : Finset V := (Finset.univ.filter
    (fun i => ∀ x ∈ S, ∀ y ∈ S, v i x = v i y)).image (fun i => v i ξ0)
  have hr_sub : ∀ ξ ∈ S, r ⊆ q ξ := by
    intro ξ hξ x hx
    simp only [r, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [hi ξ0 hξ0 ξ hξ]; exact (hv ξ hξ).1 i
  obtain ⟨ξ1, hξ1, hne⟩ : ∃ ξ1 ∈ S, q ξ1 ≠ r := by
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_two hS
    by_cases h : q x = r
    · exact ⟨y, hy, fun h' => hxy (qinj (h.trans h'.symm))⟩
    · exact ⟨x, hx, h⟩
  have hrnd : ¬ Dom G n r :=
    (qmin ξ1).2 r (Finset.ssubset_iff_subset_ne.mpr ⟨hr_sub ξ1 hξ1, Ne.symm hne⟩)
  let Z : Set W := {b : W | ¬ ∃ x ∈ r, G.Adj x (n, b)}
  let E : W → Set W := fun ξ => ⋃ η ∈ S ∩ Iic ξ, {b : W | ¬ ∃ x ∈ q η, G.Adj x (n, b)}
  have hE (ξ : W) : (E ξ).Countable :=
    ((countable_Iic ξ).mono inter_subset_right).biUnion fun η _ => (qmin η).1
  have hy (ξ : W) : ∃ b, b ∈ Z ∧ b ∉ E ξ ∧ ξ < b := by
    obtain ⟨b, hbZ, hb⟩ := nonempty_diff hrnd ((hE ξ).union (countable_Iic ξ))
    rw [mem_union, not_or, mem_Iic, not_le] at hb
    exact ⟨b, hbZ, hb.1, hb.2⟩
  choose y hyZ hyE hylt using hy
  obtain ⟨S3, h3, hS3, hok3⟩ := refine hS y
  have yinj : InjOn y S3 := hok3.resolve_left fun hc => by
    obtain ⟨a, ha, -⟩ := exists_two hS3
    exact hS3 ((countable_Iic (y a)).mono fun ξ hξ => (hc ξ hξ a ha ▸ (hylt ξ).le))
  have edge : ∀ η ∈ S3, ∀ ξ ∈ S3, η < ξ → ∃ i : Fin k, G.Adj (v i η) (n, y ξ) := by
    intro η hη ξ hξ hlt
    have hmem : η ∈ S ∩ Iic ξ := ⟨h3 hη, hlt.le⟩
    have : ∃ x ∈ q η, G.Adj x (n, y ξ) := by
      by_contra hc
      exact hyE ξ (mem_biUnion hmem hc)
    obtain ⟨x, hx, hadj⟩ := this
    obtain ⟨i, rfl⟩ := (hv η (h3 hη)).2 x hx
    exact ⟨i, hadj⟩
  let c : W → W → Option (Fin k) := fun η ξ =>
    if h : η ∈ S3 ∧ ξ ∈ S3 ∧ η < ξ then some (Classical.choose (edge η h.1 ξ h.2.1 h.2.2))
    else none
  obtain ⟨o, A', B', hA', hB', hAi, hBi, hab⟩ := hBH S3 hS3 _ c
  obtain ⟨a0, ha0⟩ := hAi.nonempty
  obtain ⟨b0, hb0⟩ := hBi.nonempty
  have hcond (a b : W) (ha : a ∈ A') (hb : b ∈ B') : a ∈ S3 ∧ b ∈ S3 ∧ a < b :=
    ⟨hA' ha, hB' hb, (hab a ha b hb).1⟩
  set i0 := Classical.choose (edge a0 (hA' ha0) b0 (hB' hb0) (hab a0 ha0 b0 hb0).1) with hi0
  have ho : o = some i0 := by
    rw [← (hab a0 ha0 b0 hb0).2]; simp only [c, dif_pos (hcond a0 b0 ha0 hb0)]; rfl
  have adj : ∀ a ∈ A', ∀ b ∈ B', G.Adj (v i0 a) (n, y b) := by
    intro a ha b hb
    have hc := (hab a ha b hb).2
    simp only [c, dif_pos (hcond a b ha hb), ho, Option.some.injEq] at hc
    rw [← hc]
    exact Classical.choose_spec (edge a (hA' ha) b (hB' hb) (hab a ha b hb).1)
  have inj1 : InjOn (v i0) S := (hok i0).resolve_left fun hc => by
    apply hyZ b0
    refine ⟨v i0 ξ0, ?_, ?_⟩
    · simp only [r, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i0, hc, rfl⟩
    · rw [hc ξ0 hξ0 a0 (h3 (hA' ha0))]; exact adj a0 ha0 b0 hb0
  refine kfree_absurd hK hAi hBi (v i0) (fun b => (n, y b)) (inj1.mono (hA'.trans h3)) ?_ adj
  intro a ha b hb e
  exact yinj (hB' ha) (hB' hb) (Prod.mk.inj e).2

/-- Main combinatorial theorem. -/
theorem core (hMA : MAProp) (hBH : BHCross) (hK : KFree G) :
    ∃ R : Set V, (∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y) ∧ ∀ n, ¬ {b : W | (n, b) ∈ R}.Countable := by
  classical
  let U : Set V := ⋃ n : ℕ, ⋃ q ∈ {q | MinDom G n q}, (q : Set V)
  have hU : U.Countable :=
    countable_iUnion fun n => (minDom_countable hBH hK n).biUnion fun q _ => q.countable_toSet
  let Y : Set V := Uᶜ
  have notDom : ∀ p : Finset V, (↑p ⊆ Y) → ∀ n, ¬ Dom G n p := by
    intro p hp n hd
    obtain ⟨q, hqp, hq⟩ := exists_minDom p hd
    have hne : q.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact not_countable_univ (by simpa [Dom] using hq.1)
    obtain ⟨x, hx⟩ := hne
    exact hp (hqp hx) (mem_iUnion.mpr ⟨n, mem_biUnion hq hx⟩)
  let D : ℕ × W → Set (Cond G Y) := fun i => {c | ∃ b, i.2 < b ∧ (i.1, b) ∈ c.1}
  have hD : ∀ i, ∀ p, ∃ q ∈ D i, q ≤ p := by
    rintro ⟨n, γ⟩ p
    have hT : ¬ {b : W | ¬ ∃ x ∈ p.1, G.Adj x (n, b)}.Countable := notDom p.1 p.2.1 n
    have hinj : Function.Injective (fun b : W => (n, b)) := fun _ _ h => (Prod.mk.inj h).2
    have hC : ((fun b : W => (n, b)) ⁻¹' U ∪ Iic γ ∪ (fun b : W => (n, b)) ⁻¹' ↑p.1).Countable :=
      ((hU.preimage hinj).union (countable_Iic γ)).union (p.1.countable_toSet.preimage hinj)
    obtain ⟨b, hbT, hb⟩ := nonempty_diff hT hC
    simp only [mem_union, mem_preimage, mem_Iic, not_or] at hb
    obtain ⟨⟨hbU, hbγ⟩, -⟩ := hb
    refine ⟨⟨insert (n, b) p.1, ?_, ?_⟩, ⟨b, lt_of_not_ge hbγ, Finset.mem_insert_self _ _⟩,
      Finset.subset_insert _ _⟩
    · rw [Finset.coe_insert]; exact insert_subset hbU p.2.1
    · intro x hx z hz
      rw [Finset.mem_insert] at hx hz
      rcases hx with rfl | hx <;> rcases hz with rfl | hz
      · exact G.loopless.irrefl _
      · exact fun e => hbT ⟨z, hz, e.symm⟩
      · exact fun e => hbT ⟨x, hx, e⟩
      · exact p.2.2 x hx z hz
  have hI : #(ℕ × W) ≤ ℵ_ 1 := by
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_W, mk_nat, aleph0_mul_eq (aleph0_le_aleph 1)]
  obtain ⟨F, hFp, hFD⟩ := hMA (Cond G Y) ⟨⟨∅, by simp, by simp [Indep]⟩⟩ (ccc hBH hK Y)
    (ℕ × W) hI D hD
  refine ⟨⋃ c ∈ F, (c.1 : Set V), ?_, ?_⟩
  · intro x hx z hz
    rw [mem_iUnion₂] at hx hz
    obtain ⟨c, hc, hxc⟩ := hx
    obtain ⟨d, hd, hzd⟩ := hz
    by_cases hcd : c = d
    · subst hcd; exact c.2.2 x hxc z hzd
    · obtain ⟨r, hrc, hrd⟩ := hFp hc hd hcd
      exact r.2.2 x (hrc hxc) z (hrd hzd)
  · intro n
    apply not_countable_of_unbounded
    intro γ
    obtain ⟨c, hcF, b, hb, hbc⟩ := hFD (n, γ)
    exact ⟨b, mem_iUnion₂.mpr ⟨c, hcF, hbc⟩, hb⟩

end E597
