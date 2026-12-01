import E597.Main
import E597.BH

/-!
# Final form: `MA_{ℵ₁}` refutes the Baumgartner variant of Erdős 597

The only hypothesis is `MAProp`, a consequence of Martin's axiom for `ℵ₁` dense sets (any
generic filter is a pairwise compatible family). Since `ZFC + MA_{ℵ₁}` is consistent
(Solovay–Tennenbaum) and ccc forcing preserves inaccessible cardinals, this shows
`Erdos597.erdos_597.variants.baumgartner` cannot be proved in ZFC or in Lean.
-/

namespace E597

theorem baumgartner_variant_false_under_MA (hMA : MAProp) :
    ¬ (type_of% @Erdos597.erdos_597.variants.baumgartner) :=
  baumgartner_variant_fails hMA (bhCross_of_ma hMA)

end E597
