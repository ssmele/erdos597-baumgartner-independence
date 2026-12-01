# Erdős Problem 597, Baumgartner variant: independent of ZFC

Erdős [Er87, p. 224] reported that Baumgartner showed

$$\omega_1^2 \not\to (\omega_1\omega, K_{\aleph_0,\aleph_0})^2,$$

with no proof and no hypothesis stated. This statement appears in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) as
`Erdos597.erdos_597.variants.baumgartner`. This repository proves in Lean 4 that it is
**independent of ZFC**:

| Theorem | Statement |
|---|---|
| `E597.CHside.ch_baumgartner` | CH (`𝔠 = ℵ₁`) implies ω₁² ↛ (ω₁ω, K_{ℵ₀,ℵ₀})² |
| `E597.baumgartner_variant_false_under_MA` | `E597.MAProp` (a consequence of MA_ℵ₁) implies ω₁² → (ω₁ω, K_{ℵ₀,ℵ₀})² |
| `E597.baumgartner_variant_independent` | both, for the formal-conjectures statement (commit `9097e2f`) |

Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

ZFC + CH (Gödel) and ZFC + MA_ℵ₁ (Solovay–Tennenbaum) are consistent if ZFC is, so the
statement can be neither proved nor refuted without an extra hypothesis such as CH.

## Proof outline

**MA_ℵ₁ side** (`Core.lean`, `BH.lean`, `Main.lean`). Let the blue graph on ω₁·ω (the first
ω rows of ω₁²) contain no K_{ℵ₀,ℵ₀}.
1. Finite red sets, ordered by reverse inclusion, form a ccc poset.
2. Only countably many vertices lie in minimal finite sets that dominate a row.
3. Deleting those vertices, every row stays dense, and MA gives a red set that is uncountable in
   every row, of order type ω₁ω.

Steps 1 and 2 use a cross form of the Baumgartner–Hajnal partition theorem. `BH.lean` derives
it from MA_ℵ₁ with a Mathias-type forcing.

**CH side** (`CH.lean`, `CHMain.lean`).
1. Enumerate all countable "patterns" (infinitely many rows, infinitely many points per row) in
   order type ω₁.
2. By recursion, give each vertex x a set Γ(x) of points in higher rows: at most one per row,
   almost disjoint from every earlier Γ, and meeting every earlier pattern above x.
3. Colour x blue to the points of Γ(x). Meeting patterns rules out a red set of type ω₁ω;
   almost disjointness rules out a blue K_{ℵ₀,ℵ₀}.

## Building

```
lake exe cache get
lake build
lake env lean Check.lean
```

## Credits

- Statement: Erdős [Er87]; Lean statement from google-deepmind/formal-conjectures.
- The CH construction adapts the sparse nested graph of Howe, Huffman, Kohlmeyer and Kruer
  ([Ghuffy1/erdos-597](https://github.com/Ghuffy1/erdos-597)).
- Some helper lemmas adapt Cameron Lyons' proof of `Erdos597.erdos_597` in
  [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents).
- Written by Stone Mele with Claude (Anthropic).

[Er87] P. Erdős, *Some problems on finite and infinite graphs*, Logic and Combinatorics
(Arcata, 1985), Contemp. Math. 65 (1987), 223–228.

License: Apache-2.0.
