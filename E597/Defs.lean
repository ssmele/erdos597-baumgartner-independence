module

public import Mathlib

/-!
# Definitions shared with `Challenge.lean`

`OrdinalGraphRamsey` is copied verbatim from `Erdos597.OrdinalGraphRamsey` in
google-deepmind/formal-conjectures (`FormalConjectures/ErdosProblems/597.lean`, Apache-2.0).
-/

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal Ordinal

namespace E597

/--
The graph-target ordinal partition relation $\alpha \to (\beta, G)^2$: for every red/blue
colouring of the edges of the complete graph on $\alpha$, either there is a red clique of
order type $\beta$, or there is a blue copy of the graph $G$ (an injective map sending the
edges of $G$ to blue edges).
-/
def OrdinalGraphRamsey {W : Type*} (α β : Ordinal.{0}) (G : SimpleGraph W) : Prop :=
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    (∃ s, red.IsClique s ∧ typeLT s = β) ∨
    (∃ f : W → α.ToType, Function.Injective f ∧
      ∀ a b, G.Adj a b → blue.Adj (f a) (f b))

/-- Countable chain condition: every set of pairwise incompatible elements is countable. -/
def CCC (P : Type) [Preorder P] : Prop :=
  ∀ A : Set P, A.Pairwise (fun p q => ¬ ∃ r, r ≤ p ∧ r ≤ q) → A.Countable

/-- A consequence of Martin's axiom `MA_{ℵ₁}`: for every nonempty ccc preorder and every family
of at most `ℵ₁` dense sets, some pairwise compatible family meets all of them (any generic
filter is such a family). -/
def MAProp : Prop :=
  ∀ (P : Type) [Preorder P], Nonempty P → CCC P → ∀ (I : Type), #I ≤ ℵ_ 1 →
    ∀ D : I → Set P, (∀ i, ∀ p, ∃ q ∈ D i, q ≤ p) →
      ∃ F : Set P, F.Pairwise (fun p q => ∃ r, r ≤ p ∧ r ≤ q) ∧ ∀ i, (F ∩ D i).Nonempty

end E597
