import E597.CH

/-!
# CH ⊢ Baumgartner's relation `ω₁² ↛ (ω₁·ω, K_{ω,ω})²`

`rows_seq` adapts the row-extraction argument of Cameron Lyons' proof of
`Erdos597.erdos_597` in lefttosolve2/open-math-agents (Apache-2.0).
-/

open Set Cardinal Ordinal
open scoped Cardinal Ordinal

namespace E597.CHside

/-- A set of order type `ω₁·ω` has an increasing sequence of uncountable rows. -/
theorem rows_seq (s : Set Grid) (ht : typeLT s = (ω₁ : Ordinal.{0}) * ω) :
    ∃ a : ℕ → W, StrictMono a ∧ ∀ n, ¬ {b : W | toLex (a n, b) ∈ s}.Countable := by
  classical
  have same : typeLT (ℕ ×ₗ W) = typeLT s := by
    rw [ht]
    exact (type_prod_lex (α := W) (β := ℕ) (· < ·) (· < ·)).trans
      (congrArg₂ _ (type_toType _) type_nat_lt)
  obtain ⟨e⟩ := Ordinal.type_eq.mp same
  let f (n : ℕ) (x : W) : Grid := (e (toLex (n, x))).1
  have inj (n : ℕ) : Function.Injective (f n) := fun _ _ h =>
    congrArg (fun p : ℕ ×ₗ W => (ofLex p).2) (e.injective (Subtype.ext h))
  have ordered {i j : ℕ} (lt : i < j) (x y : W) : f i x < f j y :=
    e.map_rel_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl lt))
  let R (n : ℕ) (a : W) := {b : W | toLex (a, b) ∈ range (f n)}
  have exists_row (n : ℕ) : ∃ a : W, ¬ (R n a).Countable := by
    by_contra! all
    let cap := row (f (n + 1) (Classical.arbitrary W))
    have count : (range (f n)).Countable :=
      ((countable_Iic cap).biUnion fun a _ => (all a).image fun b => toLex (a, b)).mono <| by
        rintro _ ⟨x, rfl⟩
        refine mem_iUnion₂.mpr ⟨row (f n x), ?_, (ofLex (f n x)).2, ⟨x, rfl⟩, rfl⟩
        exact Prod.Lex.monotone_fst _ _ (ordered (Nat.lt_succ_self n) x _).le
    exact not_countable_univ
      (countable_of_injective_of_countable_image (inj n).injOn (by simpa using count))
  choose a ha using exists_row
  have incl (n : ℕ) (v : W) : R n v ⊆ {b : W | toLex (v, b) ∈ s} := by
    rintro b ⟨x, hx⟩; change toLex (v, b) ∈ s; rw [← hx]; exact (e (toLex (n, x))).2
  refine ⟨a, fun n m hnm => ?_, fun n h => ha n (h.mono (incl n (a n)))⟩
  obtain ⟨c, y, hy⟩ : (R m (a m)).Nonempty :=
    nonempty_iff_ne_empty.mpr fun h => ha m (h ▸ countable_empty)
  obtain ⟨d, x, hx⟩ : (R n (a n)).Nonempty :=
    nonempty_iff_ne_empty.mpr fun h => ha n (h ▸ countable_empty)
  have hle : a n ≤ a m := by
    have := ordered hnm x y
    rw [hx, hy] at this
    rcases Prod.Lex.toLex_lt_toLex.mp this with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  refine lt_of_le_of_ne hle fun heq => ha n ((countable_Iic c).mono fun d' ⟨x', hx'⟩ => ?_)
  have := ordered hnm x' y
  rw [hx', hy] at this
  rcases Prod.Lex.toLex_lt_toLex.mp this with h | ⟨-, h⟩
  · exact absurd heq h.ne
  · exact h.le

theorem mk_Grid : #Grid = ℵ_ 1 := by
  rw [show #Grid = #(W × W) from Cardinal.mk_congr toLex.symm, mk_prod, Cardinal.lift_id,
    mk_W, mul_eq_self (aleph0_le_aleph 1)]

theorem mk_patterns (hCH : Cardinal.continuum.{0} = ℵ_ 1) : #(ℕ → ℕ → Grid) ≤ #W := by
  rw [mk_W]
  have h1 : #(ℕ → ℕ → Grid) = ((ℵ_ 1) ^ ℵ₀) ^ ℵ₀ := by
    rw [mk_arrow, mk_arrow, mk_Grid, mk_nat]; simp
  rw [h1, ← hCH, ← two_power_aleph0, ← power_mul, ← power_mul, aleph0_mul_aleph0,
    aleph0_mul_aleph0]

theorem ch_baumgartner (hCH : Cardinal.continuum.{0} = ℵ_ 1) :
    ¬ Erdos597.OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) (completeBipartiteGraph ℕ ℕ) := by
  classical
  obtain ⟨en⟩ : Nonempty (W ≃ Grid) := Cardinal.eq.mp (by rw [mk_W, mk_Grid])
  obtain ⟨ι⟩ := mk_patterns hCH
  let pat : W → ℕ → ℕ → Grid := Function.invFun ι
  have pat_ι (p : ℕ → ℕ → Grid) : pat (ι p) = p := Function.leftInverse_invFun ι.injective p
  have hebx (α : W) : ∃ f : ℕ → W, Iio α ⊆ range f :=
    countable_iff_exists_subset_range.mp ((countable_Iic α).mono Iio_subset_Iic_self)
  choose eb heb using hebx
  let Γ' : Grid → Set Grid := fun x => Γ pat en eb (en.symm x)
  have hup : ∀ x y, y ∈ Γ' x → row x < row y := fun x y hy => by
    simpa using Γ_above (en.symm x) hy
  have had : ∀ x x', x ≠ x' → (Γ' x ∩ Γ' x').Finite := by
    intro x x' hne
    rcases lt_trichotomy (en.symm x) (en.symm x') with h | h | h
    · rw [inter_comm]; exact Γ_almostDisjoint heb h
    · exact absurd (en.symm.injective h) hne
    · exact Γ_almostDisjoint heb h
  let blueG : SimpleGraph Grid :=
    { Adj := Adj Γ'
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have ht : typeLT Grid = typeLT ((ω_ 1 ^ (2 : ℕ) : Ordinal.{0}).ToType) := by
    change type (Prod.Lex (α := W) (β := W) (· < ·) (· < ·)) = _
    rw [type_prod_lex, type_toType, type_toType]; simp [pow_two]
  obtain ⟨e⟩ := Ordinal.type_eq.mp ht
  let blue := blueG.comap e.symm
  intro hR
  rcases hR blueᶜ blue isCompl_compl.symm with ⟨s, hs, htype⟩ | ⟨f, hf, hmap⟩
  · -- a red set of type `ω₁·ω` contains a blue edge
    let g : s → Grid := fun x => e.symm x.1
    have hg : StrictMono g := fun _ _ h => e.symm.map_rel_iff.mpr h
    obtain ⟨a, ha_mono, ha⟩ := rows_seq (range g)
      ((hg.orderIso g).toRelIsoLT.ordinalType_congr.symm.trans htype)
    have hU (i : ℕ) : {b : W | toLex (a (i + 1), b) ∈ range g}.Infinite :=
      fun h => ha (i + 1) h.countable
    let p : ℕ → ℕ → Grid := fun i j => toLex (a (i + 1), ((hU i).natEmbedding _ j).1)
    have hp_mem (i j : ℕ) : p i j ∈ range g := ((hU i).natEmbedding _ j).2
    let ν := ι p
    have hbad : {b : W | en.symm (toLex (a 0, b)) ≤ ν}.Countable :=
      (countable_Iic ν).preimage fun b b' h => by
        have := en.symm.injective h; simpa using this
    obtain ⟨b, hbs, hbν⟩ := nonempty_diff (ha 0) hbad
    have hbν' : ν < en.symm (toLex (a 0, b)) := not_le.mp hbν
    have hel : Elig (pat ν) (en (en.symm (toLex (a 0, b)))) := by
      rw [pat_ι, Equiv.apply_symm_apply]
      refine ⟨fun i j => rfl, fun i i' h => ?_, fun i j j' h => ?_, fun i j => ?_⟩
      · exact Nat.succ_injective (ha_mono.injective h)
      · have h' := congrArg (fun z : Grid => (ofLex z).2) h
        exact (hU i).natEmbedding _ |>.injective (Subtype.ext h')
      · exact ha_mono (Nat.succ_pos i)
    obtain ⟨i, j, hij⟩ := Γ_meets heb hbν' hel
    rw [pat_ι] at hij
    obtain ⟨u, hu⟩ := hbs
    obtain ⟨v, hv⟩ := hp_mem i j
    have hrow : row (toLex (a 0, b)) ≠ row (p i j) := (ha_mono (Nat.succ_pos i)).ne
    have hne : u ≠ v := fun h => hrow (by rw [← hu, ← hv, h])
    have hred := hs u.2 v.2 (fun h => hne (Subtype.ext h))
    rw [SimpleGraph.compl_adj] at hred
    apply hred.2
    change blueG.Adj (g u) (g v)
    rw [hu, hv]
    exact ⟨fun h => hrow (by rw [h]), Or.inl hij⟩
  · -- a blue `K_{ω,ω}` is impossible
    let A := range fun m : ℕ => e.symm (f (Sum.inl m))
    let B := range fun m : ℕ => e.symm (f (Sum.inr m))
    have hinjA : Function.Injective fun m : ℕ => e.symm (f (Sum.inl m)) := fun _ _ h =>
      Sum.inl_injective (hf (e.symm.injective h))
    have hinjB : Function.Injective fun m : ℕ => e.symm (f (Sum.inr m)) := fun _ _ h =>
      Sum.inr_injective (hf (e.symm.injective h))
    refine no_K hup had A B (infinite_range_of_injective hinjA)
      (infinite_range_of_injective hinjB) ?_
    rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩
    exact hmap (Sum.inl m) (Sum.inr m') (by simp [completeBipartiteGraph])

/-- **CH proves the Baumgartner variant of Erdős 597.** -/
theorem baumgartner_variant_of_CH (hCH : Cardinal.continuum.{0} = ℵ_ 1) :
    type_of% @Erdos597.erdos_597.variants.baumgartner :=
  ch_baumgartner hCH

end E597.CHside
