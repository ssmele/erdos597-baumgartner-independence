import FormalConjectures.ErdosProblems.«597»

/-!
# Martin's axiom refutes Baumgartner's relation: basic definitions and lemmas

`countable_Iic` and `not_countable_univ` follow Cameron Lyons' proof of `Erdos597.erdos_597`
in lefttosolve2/open-math-agents (Apache-2.0).

Vertices of `ω₁·ω` are pairs `(n, b) : ℕ × W` (block `n`, position `b`), with `W = ω₁.ToType`.
-/

open Set Cardinal Ordinal
open scoped Cardinal Ordinal

namespace E597

abbrev W := (ω₁ : Ordinal.{0}).ToType
abbrev V := ℕ × W

instance : Nonempty W := nonempty_toType_iff.mpr (omega_pos 1).ne'

theorem countable_Iic (a : W) : (Iic a).Countable := by
  have h : (Iio a).Countable := Cardinal.le_aleph0_iff_set_countable.mp <|
    Cardinal.lt_aleph_one_iff.mp <| by simpa [W] using Cardinal.mk_Iio_lt a (by simp [W])
  simpa only [Iio_insert] using h.insert a

theorem mk_W : #W = ℵ_ 1 := by rw [mk_toType, card_omega]

theorem not_countable_univ : ¬ (univ : Set W).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, mk_univ, mk_W]
  exact not_le.mpr aleph0_lt_aleph_one

theorem exists_gt (a : W) : ∃ b : W, a < b := by
  by_contra! h
  exact not_countable_univ ((countable_Iic a).mono fun b _ => h b)

/-- A countable union of countable sets: an unbounded countable subset of `W` is impossible. -/
theorem not_countable_of_unbounded {S : Set W} (h : ∀ γ : W, ∃ b ∈ S, γ < b) :
    ¬ S.Countable := by
  intro hS
  apply not_countable_univ
  refine (hS.biUnion fun b _ => countable_Iic b).mono fun γ _ => ?_
  obtain ⟨b, hb, hγ⟩ := h γ
  exact mem_biUnion hb hγ.le

theorem nonempty_diff {Z C : Set W} (hZ : ¬ Z.Countable) (hC : C.Countable) :
    (Z \ C).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
  exact hZ (hC.mono h)

theorem exists_two {S : Set W} (hS : ¬ S.Countable) : ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
  obtain ⟨x, hx, -⟩ := nonempty_diff hS (countable_empty : (∅ : Set W).Countable)
  obtain ⟨y, hy, hyx⟩ := nonempty_diff hS (countable_singleton x)
  exact ⟨x, hx, y, hy, fun h => hyx (by simp [h])⟩

/-- An uncountable set admits an injection from `W`. -/
theorem exists_embedding {α : Type} {A : Set α} (hA : ¬ A.Countable) : Nonempty (W ↪ A) := by
  have h : ℵ₀ < #A := by
    rw [← not_le, Cardinal.le_aleph0_iff_set_countable]; exact hA
  have h1 : #W ≤ #A := by
    rw [mk_W, ← succ_aleph0]; exact Order.succ_le_of_lt h
  exact h1

/- ### Refining uncountable sets -/

/-- `g` is constant or injective on `S`. -/
def SlotOK {α : Type*} (g : W → α) (S : Set W) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, g x = g y) ∨ InjOn g S

theorem SlotOK.mono {α : Type*} {g : W → α} {S T : Set W} (h : SlotOK g S) (hT : T ⊆ S) :
    SlotOK g T := by
  rcases h with h | h
  · exact Or.inl fun x hx y hy => h x (hT hx) y (hT hy)
  · exact Or.inr (h.mono hT)

theorem refine {α : Type*} {S : Set W} (hS : ¬ S.Countable) (f : W → α) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ SlotOK f S' := by
  classical
  by_cases h : ∃ v, ¬ {x | x ∈ S ∧ f x = v}.Countable
  · obtain ⟨v, hv⟩ := h
    exact ⟨_, fun x hx => hx.1, hv, Or.inl fun x hx y hy => hx.2.trans hy.2.symm⟩
  · push Not at h
    have himg : ¬ (f '' S).Countable := by
      intro hc
      apply hS
      refine (hc.biUnion fun v _ => h v).mono fun x hx => ?_
      exact mem_biUnion (mem_image_of_mem f hx) ⟨hx, rfl⟩
    let g := Function.invFunOn f S
    have hg (v : α) (hv : v ∈ f '' S) : g v ∈ S ∧ f (g v) = v := by
      obtain ⟨x, hx, rfl⟩ := hv
      exact ⟨Function.invFunOn_mem ⟨x, hx, rfl⟩, Function.invFunOn_eq ⟨x, hx, rfl⟩⟩
    refine ⟨g '' (f '' S), ?_, ?_, Or.inr ?_⟩
    · rintro _ ⟨v, hv, rfl⟩; exact (hg v hv).1
    · intro hc
      apply himg
      refine (hc.image f).mono fun v hv => ?_
      exact ⟨g v, ⟨v, hv, rfl⟩, (hg v hv).2⟩
    · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ e
      rw [(hg v hv).2, (hg w hw).2] at e
      rw [e]

theorem refine_all {α : Type*} (k : ℕ) {S : Set W} (hS : ¬ S.Countable) (f : Fin k → W → α) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∀ i, SlotOK (f i) S' := by
  have key : ∀ m ≤ k, ∃ S' ⊆ S, ¬ S'.Countable ∧ ∀ i : Fin k, i.val < m → SlotOK (f i) S' := by
    intro m
    induction m with
    | zero => intro _; exact ⟨S, subset_rfl, hS, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨S1, h1, hS1, hp⟩ := ih (by omega)
      obtain ⟨S2, h2, hS2, hq⟩ := refine hS1 (f ⟨m, hm⟩)
      refine ⟨S2, h2.trans h1, hS2, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact (hp i hi).mono h2
      · have : i = ⟨m, hm⟩ := Fin.ext hi
        subst this; exact hq
  obtain ⟨S', h, hS', hp⟩ := key k le_rfl
  exact ⟨S', h, hS', fun i => hp i i.2⟩

/-- On an uncountable set, a map into a countable type is constant on an uncountable subset. -/
theorem refine_const {α : Type*} [Countable α] {S : Set W} (hS : ¬ S.Countable) (f : W → α) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∀ x ∈ S', ∀ y ∈ S', f x = f y := by
  obtain ⟨S', h, hS', hok⟩ := refine hS f
  rcases hok with hc | hi
  · exact ⟨S', h, hS', hc⟩
  · exact absurd ((mapsTo_image f S').countable_of_injOn hi (Set.to_countable _)) hS'

/- ### Hypotheses -/

/-- No blue `K_{ω,ω}`: no two infinite vertex sets with all cross pairs adjacent.
(Such sets are automatically disjoint since graphs are loopless.) -/
def KFree {X : Type*} (G : SimpleGraph X) : Prop :=
  ¬ ∃ A B : Set X, A.Infinite ∧ B.Infinite ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

/-- The cross form of the Baumgartner–Hajnal theorem `ω₁ → (ω·2)²_k`: every colouring of pairs
from an uncountable subset of `ω₁` with finitely many colours has infinite sets `A < B` with all
cross pairs of one colour. (It follows from `ω₁ → (ω·2)²_k`: take the first and last `ω` points
of a homogeneous set of type `ω·2`.) -/
def BHCross : Prop :=
  ∀ (S : Set W), ¬ S.Countable → ∀ (C : Type) [Finite C] (c : W → W → C),
    ∃ i : C, ∃ A B : Set W, A ⊆ S ∧ B ⊆ S ∧ A.Infinite ∧ B.Infinite ∧
      ∀ a ∈ A, ∀ b ∈ B, a < b ∧ c a b = i

/-- Countable chain condition: every set of pairwise incompatible conditions is countable. -/
def CCC (P : Type) [Preorder P] : Prop :=
  ∀ A : Set P, A.Pairwise (fun p q => ¬ ∃ r, r ≤ p ∧ r ≤ q) → A.Countable

/-- A consequence of `MA_{ℵ₁}`: for a nonempty ccc preorder and at most `ℵ₁` dense sets, some
pairwise compatible family meets all of them (any generic filter is such a family). -/
def MAProp : Prop :=
  ∀ (P : Type) [Preorder P], Nonempty P → CCC P → ∀ (I : Type), #I ≤ ℵ_ 1 →
    ∀ D : I → Set P, (∀ i, ∀ p, ∃ q ∈ D i, q ≤ p) →
      ∃ F : Set P, F.Pairwise (fun p q => ∃ r, r ≤ p ∧ r ≤ q) ∧ ∀ i, (F ∩ D i).Nonempty

end E597
