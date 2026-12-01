module

public import E597.Main
public import E597.BH
public import E597.CHMain

/-!
# Final theorems

* `E597.positive_of_MA'`: under `MAProp` (a consequence of `MA_{ℵ₁}`),
  `ω₁² → (ω₁·ω, K_{ℵ₀,ℵ₀})²`.
* `E597.baumgartner_of_CH'`: under CH, `ω₁² ↛ (ω₁·ω, K_{ℵ₀,ℵ₀})²`.
-/

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal Ordinal

namespace E597

theorem positive_of_MA' (hMA : MAProp) :
    OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) (completeBipartiteGraph ℕ ℕ) :=
  main hMA (bhCross_of_ma hMA)

theorem baumgartner_of_CH' (hCH : Cardinal.continuum.{0} = ℵ_ 1) :
    ¬ OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) (completeBipartiteGraph ℕ ℕ) :=
  CHside.ch_baumgartner hCH

end E597
