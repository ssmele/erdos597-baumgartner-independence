module

public import Mathlib

/-!
# Baumgartner's relation for Erdős Problem 597 is independent of ZFC

Erdős [Er87, p. 224] reported that Baumgartner showed
$\omega_1^2 \not\to (\omega_1\omega, K_{\aleph_0,\aleph_0})^2$: some red/blue colouring of
the pairs of $\omega_1^2$ has no red set of order type $\omega_1\omega$ and no blue copy of the
complete bipartite graph $K_{\aleph_0,\aleph_0}$. No hypothesis is stated there.

The two theorems below show that this relation is independent of ZFC:

* `E597.baumgartner_of_CH`: under the continuum hypothesis $\mathfrak c = \aleph_1$, the
  negative relation $\omega_1^2 \not\to (\omega_1\omega, K_{\aleph_0,\aleph_0})^2$ holds.
* `E597.positive_of_MA`: under `MAProp`, a consequence of Martin's axiom $\mathsf{MA}_{\aleph_1}$,
  the positive relation $\omega_1^2 \to (\omega_1\omega, K_{\aleph_0,\aleph_0})^2$ holds.

Since ZFC + CH (Gödel) and ZFC + $\mathsf{MA}_{\aleph_1}$ (Solovay–Tennenbaum) are both consistent
if ZFC is, the relation can be neither proved nor refuted in ZFC. That consequence is
metamathematical and is not itself stated in Lean.

`OrdinalGraphRamsey` is copied verbatim from `Erdos597.OrdinalGraphRamsey` in
google-deepmind/formal-conjectures (`FormalConjectures/ErdosProblems/597.lean`, Apache-2.0); the
statement `¬ OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) (completeBipartiteGraph ℕ ℕ)` is
that repository's `Erdos597.erdos_597.variants.baumgartner`.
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

/-- **Under CH, Baumgartner's relation holds**: there is a red/blue colouring of the pairs of
$\omega_1^2$ with no red set of order type $\omega_1\omega$ and no blue $K_{\aleph_0,\aleph_0}$. -/
theorem baumgartner_of_CH (hCH : Cardinal.continuum.{0} = ℵ_ 1) :
    ¬ OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) (completeBipartiteGraph ℕ ℕ) := by
  sorry

/-- **Under Martin's axiom, Baumgartner's relation fails**: every red/blue colouring of the pairs
of $\omega_1^2$ has a red set of order type $\omega_1\omega$ or a blue $K_{\aleph_0,\aleph_0}$. -/
theorem positive_of_MA (hMA : MAProp) :
    OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) (completeBipartiteGraph ℕ ℕ) := by
  sorry

end E597
