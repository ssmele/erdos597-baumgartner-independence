module

public import E597

/-!
# Proofs of the Challenge statements

Comparator checks that these declarations have exactly the statements in `Challenge.lean` and use
only the standard axioms.
-/

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal Ordinal

namespace E597

theorem baumgartner_of_CH (hCH : Cardinal.continuum.{0} = ℵ_ 1) :
    ¬ OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) (completeBipartiteGraph ℕ ℕ) :=
  baumgartner_of_CH' hCH

theorem positive_of_MA (hMA : MAProp) :
    OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) (completeBipartiteGraph ℕ ℕ) :=
  positive_of_MA' hMA

end E597
