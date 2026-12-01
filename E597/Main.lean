import E597.Core

/-!
# Main theorem: under `MA_{ℵ₁}` (and the Baumgartner–Hajnal theorem) every colouring of
`ω₁²` has a red set of type `ω₁·ω` or a blue `K_{ω,ω}`.

Consequently the negative relation `ω₁² ↛ (ω₁·ω, K_{ω,ω})²`, stated in formal-conjectures as
`Erdos597.erdos_597.variants.baumgartner`, is refuted by `MA_{ℵ₁}` and is not a ZFC theorem.
-/

open Set Cardinal Ordinal
open scoped Cardinal Ordinal

namespace E597

abbrev Grid := W ×ₗ W

theorem iso_of_uncountable (S : Set W) (hS : ¬ S.Countable) : Nonempty (W ≃o S) := by
  have h1 : typeLT S ≤ typeLT W := (OrderEmbedding.subtype S).ltEmbedding.ordinal_type_le
  have h3 : (ℵ_ 1).ord ≤ typeLT S := by
    rw [Cardinal.ord_le, card_type]
    have h : ℵ₀ < #S := by rw [← not_le, Cardinal.le_aleph0_iff_set_countable]; exact hS
    rw [← succ_aleph0]; exact Order.succ_le_of_lt h
  have h2 : typeLT W ≤ typeLT S :=
    calc typeLT W = ω_ 1 := type_toType _
      _ = (ℵ_ 1).ord := (ord_aleph 1).symm
      _ ≤ typeLT S := h3
  obtain ⟨e⟩ := Ordinal.type_eq.mp (le_antisymm h2 h1)
  exact ⟨OrderIso.ofRelIsoLT e⟩

noncomputable def iota : ℕ → W
  | 0 => Classical.arbitrary W
  | n + 1 => Classical.choose (exists_gt (iota n))

theorem iota_strictMono : StrictMono iota :=
  strictMono_nat_of_lt_succ fun n => Classical.choose_spec (exists_gt (iota n))

theorem main (hMA : MAProp) (hBH : BHCross) :
    Erdos597.OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) (completeBipartiteGraph ℕ ℕ) := by
  classical
  intro red blue hc
  have ht : typeLT Grid = typeLT ((ω_ 1 ^ (2 : ℕ) : Ordinal.{0}).ToType) := by
    change type (Prod.Lex (α := W) (β := W) (· < ·) (· < ·)) = _
    rw [type_prod_lex, type_toType, type_toType]; simp [pow_two]
  obtain ⟨e⟩ := Ordinal.type_eq.mp ht
  let emb : V → (ω_ 1 ^ (2 : ℕ) : Ordinal.{0}).ToType := fun x => e (toLex (iota x.1, x.2))
  have emb_lt {x y : V} (h : iota x.1 < iota y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)) : emb x < emb y := by
    apply e.map_rel_iff.mpr
    rw [Prod.Lex.toLex_lt_toLex]
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h1], h2⟩
  have emb_inj : Function.Injective emb := by
    intro x y h
    have h' := e.injective h
    simp only [toLex_inj, Prod.mk.injEq] at h'
    exact Prod.ext (iota_strictMono.injective h'.1) h'.2
  let G : SimpleGraph V := blue.comap emb
  by_cases hK : KFree G
  · left
    obtain ⟨R, hR, hcount⟩ := core hMA hBH hK
    refine ⟨emb '' R, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      rw [hc.eq_compl, SimpleGraph.compl_adj]
      exact ⟨hne, hR x hx y hy⟩
    · let φ : ∀ n : ℕ, W ≃o {b | (n, b) ∈ R} := fun n => (iso_of_uncountable _ (hcount n)).some
      let g : ℕ ×ₗ W → emb '' R := fun z =>
        ⟨emb ((ofLex z).1, (φ (ofLex z).1 (ofLex z).2).1),
          ⟨_, (φ (ofLex z).1 (ofLex z).2).2, rfl⟩⟩
      have gmono : StrictMono g := by
        intro z w hzw
        change emb _ < emb _
        apply emb_lt
        obtain ⟨⟨n, a⟩, rfl⟩ := toLex.surjective z
        obtain ⟨⟨m, b⟩, rfl⟩ := toLex.surjective w
        rcases Prod.Lex.toLex_lt_toLex.mp hzw with h | ⟨rfl, h⟩
        · exact Or.inl (iota_strictMono h)
        · exact Or.inr ⟨rfl, (φ n).strictMono h⟩
      have gsurj : Function.Surjective g := by
        rintro ⟨_, ⟨⟨n, b⟩, hb, rfl⟩⟩
        refine ⟨toLex (n, (φ n).symm ⟨b, hb⟩), ?_⟩
        apply Subtype.ext
        simp only [g, ofLex_toLex]
        have := congrArg Subtype.val ((φ n).apply_symm_apply ⟨b, hb⟩)
        exact congrArg (fun t => emb (n, t)) this
      have iso := StrictMono.orderIsoOfSurjective g gmono gsurj
      rw [← iso.toRelIsoLT.ordinalType_congr]
      exact (type_prod_lex (α := W) (β := ℕ) (· < ·) (· < ·)).trans
        (congrArg₂ _ (type_toType _) type_nat_lt)
  · right
    simp only [KFree, not_not] at hK
    obtain ⟨A, B, hA, hB, hAB⟩ := hK
    let fA := hA.natEmbedding A
    let fB := hB.natEmbedding B
    have hdisj (m m' : ℕ) : (fA m : V) ≠ fB m' := (hAB _ (fA m).2 _ (fB m').2).ne
    refine ⟨Sum.elim (fun m => emb (fA m)) (fun m => emb (fB m)), ?_, ?_⟩
    · rintro (m | m) (m' | m') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg _ (fA.injective (Subtype.ext (emb_inj h)))
      · exact (hdisj m m' (emb_inj h)).elim
      · exact (hdisj m' m (emb_inj h).symm).elim
      · exact congrArg _ (fB.injective (Subtype.ext (emb_inj h)))
    · rintro (m | m) (m' | m') h <;> simp [completeBipartiteGraph] at h
      · exact hAB _ (fA m).2 _ (fB m').2
      · exact (hAB _ (fA m').2 _ (fB m).2).symm

/-- The Baumgartner variant of Erdős 597 fails under `MA_{ℵ₁}` (given Baumgartner–Hajnal). -/
theorem baumgartner_variant_fails (hMA : MAProp) (hBH : BHCross) :
    ¬ (type_of% @Erdos597.erdos_597.variants.baumgartner) :=
  fun h => h (main hMA hBH)

end E597
