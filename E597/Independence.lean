import E597.Final
import E597.CHMain

/-!
# Independence of `Erdos597.erdos_597.variants.baumgartner`

* `E597.baumgartner_variant_false_under_MA` : `MAProp → ¬ target`
* `E597.CHside.baumgartner_variant_of_CH` : `𝔠 = ℵ₁ → target`

`MAProp` follows from Martin's axiom `MA_{ℵ₁}`. Both `ZFC + CH` (Gödel) and `ZFC + MA_{ℵ₁}`
(Solovay–Tennenbaum) are consistent if ZFC is, so the target is neither provable nor refutable.
-/

namespace E597

theorem baumgartner_variant_independent :
    (Cardinal.continuum.{0} = Cardinal.aleph 1 →
        type_of% @Erdos597.erdos_597.variants.baumgartner) ∧
      (MAProp → ¬ type_of% @Erdos597.erdos_597.variants.baumgartner) :=
  ⟨CHside.baumgartner_variant_of_CH, baumgartner_variant_false_under_MA⟩

end E597
