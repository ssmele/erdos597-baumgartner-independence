module

public import E597.Basic

/-!
# CH proves Baumgartner's relation `ω₁² ↛ (ω₁·ω, K_{ω,ω})²`

Vertices of `ω₁²` are `Grid = W ×ₗ W` (row, column). Under CH we enumerate all "patterns"
`p : ℕ → ℕ → Grid` (infinitely many distinct rows, infinitely many points in each row) in order
type `ω₁`, and enumerate the vertices as `en : W ≃ Grid`. By recursion on `α` we build
`Γ (en α)`, a set of points in higher rows, with
* at most one point in each row,
* `Γ x ∩ Γ x'` finite for `x ≠ x'` (diagonalizing against the countably many earlier sets),
* meeting every pattern enumerated before `α` that lies above the row of `en α`.
Blue edges: `y ∈ Γ x` or `x ∈ Γ y`. Almost disjointness plus "edges go to higher rows" excludes
a blue `K_{ω,ω}`; meeting patterns excludes a red set of type `ω₁·ω`.
-/

@[expose] public section

open Set Cardinal Ordinal
open scoped Cardinal Ordinal

namespace E597.CHside

abbrev Grid := W ×ₗ W

def row (x : Grid) : W := (ofLex x).1

@[simp] theorem row_toLex (a b : W) : row (toLex (a, b)) = a := rfl

/-- `p` is a pattern above `x`: rows constant along `p i`, distinct for distinct `i`,
`p i` injective, all rows above the row of `x`. -/
def Elig (p : ℕ → ℕ → Grid) (x : Grid) : Prop :=
  (∀ i j, row (p i j) = row (p i 0)) ∧ Function.Injective (fun i => row (p i 0)) ∧
    (∀ i, Function.Injective (p i)) ∧ ∀ i j, row x < row (p i j)

section Construction

variable (pat : W → ℕ → ℕ → Grid) (en : W ≃ Grid) (eb : W → ℕ → W)

/-- Points to avoid at step `t` of stage `α`: the earlier sets listed by `eb α 0, …, eb α (t-1)`. -/
noncomputable def avoid (α : W) (g : ∀ β : W, β < α → Set Grid) (t : ℕ) : Set Grid :=
  ⋃ s ∈ Finset.range t, if h : eb α s < α then g (eb α s) h else ∅

def okPoint (α : W) (g : ∀ β : W, β < α → Set Grid) (L : List Grid) (t : ℕ) (y : Grid) :
    Prop :=
  eb α t < α ∧ Elig (pat (eb α t)) (en α) ∧ (∃ i j, pat (eb α t) i j = y) ∧
    row y ∉ L.map row ∧ y ∉ avoid eb α g t

open Classical in
noncomputable def lists (α : W) (g : ∀ β : W, β < α → Set Grid) : ℕ → List Grid
  | 0 => []
  | t + 1 =>
    if h : ∃ y, okPoint pat en eb α g (lists α g t) t y then
      lists α g t ++ [Classical.choose h]
    else lists α g t

def stepΓ (α : W) (g : ∀ β : W, β < α → Set Grid) : Set Grid :=
  {y | ∃ t, y ∈ lists pat en eb α g t}

noncomputable def Γ : W → Set Grid :=
  WellFounded.fix (wellFounded_lt (α := W)) (stepΓ pat en eb)

theorem Γ_eq (α : W) : Γ pat en eb α = stepΓ pat en eb α (fun β _ => Γ pat en eb β) :=
  WellFounded.fix_eq _ _ _

variable {pat en eb}

theorem lists_mono (α : W) (g : ∀ β : W, β < α → Set Grid) {s t : ℕ} (h : s ≤ t) {y : Grid}
    (hy : y ∈ lists pat en eb α g s) : y ∈ lists pat en eb α g t := by
  induction h with
  | refl => exact hy
  | step _ ih =>
    rw [lists]
    split_ifs
    · exact List.mem_append_left _ ih
    · exact ih

/-- Every listed point was chosen at some earlier step, and is listed from then on. -/
theorem lists_chosen (α : W) (g : ∀ β : W, β < α → Set Grid) :
    ∀ t, ∀ y ∈ lists pat en eb α g t, ∃ s < t,
      okPoint pat en eb α g (lists pat en eb α g s) s y ∧ y ∈ lists pat en eb α g (s + 1)
  | 0, y, hy => by simp [lists] at hy
  | t + 1, y, hy => by
    rw [lists] at hy
    split_ifs at hy with h
    · rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨s, hs, hok⟩ := lists_chosen α g t y hy
        exact ⟨s, by omega, hok⟩
      · rw [List.mem_singleton] at hy
        refine ⟨t, by omega, hy ▸ Classical.choose_spec h, ?_⟩
        rw [lists, dif_pos h, hy]
        exact List.mem_append_right _ (List.mem_singleton_self _)
    · obtain ⟨s, hs, hok⟩ := lists_chosen α g t y hy
      exact ⟨s, by omega, hok⟩

theorem lists_nodup (α : W) (g : ∀ β : W, β < α → Set Grid) :
    ∀ t, ((lists pat en eb α g t).map row).Nodup
  | 0 => by simp [lists]
  | t + 1 => by
    rw [lists]
    split_ifs with h
    · rw [List.map_append, List.nodup_append]
      refine ⟨lists_nodup α g t, by simp, ?_⟩
      intro a ha b hb
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      rintro rfl
      exact (Classical.choose_spec h).2.2.2.1 (hb ▸ ha)
    · exact lists_nodup α g t

/-- At most one point of `Γ α` in each row. -/
theorem Γ_row_inj (α : W) {y y' : Grid} (hy : y ∈ Γ pat en eb α) (hy' : y' ∈ Γ pat en eb α)
    (h : row y = row y') : y = y' := by
  rw [Γ_eq] at hy hy'
  obtain ⟨t, ht⟩ := hy
  obtain ⟨t', ht'⟩ := hy'
  have h1 := lists_mono α _ (le_max_left t t') ht
  have h2 := lists_mono α _ (le_max_right t t') ht'
  exact List.inj_on_of_nodup_map (lists_nodup α _ _) h1 h2 h

theorem Γ_above (α : W) {y : Grid} (hy : y ∈ Γ pat en eb α) : row (en α) < row y := by
  rw [Γ_eq] at hy
  obtain ⟨t, ht⟩ := hy
  obtain ⟨s, -, ⟨hok, hel, ⟨i, j, rfl⟩, -⟩, -⟩ := lists_chosen α _ t y ht
  exact hel.2.2.2 i j

theorem Γ_almostDisjoint (heb : ∀ α, Iio α ⊆ range (eb α)) {α β : W} (hβ : β < α) :
    (Γ pat en eb α ∩ Γ pat en eb β).Finite := by
  obtain ⟨s0, hs0⟩ := heb α hβ
  refine (List.finite_toSet (lists pat en eb α (fun β _ => Γ pat en eb β) (s0 + 1))).subset ?_
  rintro y ⟨hyα, hyβ⟩
  rw [Γ_eq] at hyα
  obtain ⟨t, ht⟩ := hyα
  obtain ⟨s, -, hok⟩ := lists_chosen α _ t y ht
  by_cases hs : s ≤ s0
  · exact lists_mono α _ (by omega) hok.2
  · exfalso
    apply hok.1.2.2.2.2
    refine mem_iUnion₂.mpr ⟨s0, Finset.mem_range.mpr (by omega), ?_⟩
    rw [dif_pos (hs0 ▸ hβ : eb α s0 < α)]
    exact hs0 ▸ hyβ

theorem Γ_meets (heb : ∀ α, Iio α ⊆ range (eb α)) {α ν : W} (hν : ν < α)
    (hel : Elig (pat ν) (en α)) : ∃ i j, pat ν i j ∈ Γ pat en eb α := by
  classical
  obtain ⟨t, ht⟩ := heb α hν
  subst ht
  let g : ∀ β : W, β < α → Set Grid := fun β _ => Γ pat en eb β
  let L := lists pat en eb α g t
  obtain ⟨hrow, hinj, hpinj, habove⟩ := hel
  have hex : ∃ y, okPoint pat en eb α g L t y := by
    have hfin : {i | row (pat (eb α t) i 0) ∈ L.map row}.Finite :=
      (List.finite_toSet (L.map row)).preimage hinj.injOn
    obtain ⟨i, hi⟩ := hfin.infinite_compl.nonempty
    set r := row (pat (eb α t) i 0)
    have hsub (s : ℕ) :
        ((if h : eb α s < α then g (eb α s) h else ∅) ∩ {y | row y = r}).Subsingleton := by
      split_ifs with h
      · rintro y ⟨hy, hyr⟩ y' ⟨hy', hy'r⟩
        exact Γ_row_inj _ hy hy' (hyr.trans hy'r.symm)
      · simp
    have hAr : (avoid eb α g t ∩ {y | row y = r}).Finite := by
      refine (Set.Finite.biUnion (Finset.range t).finite_toSet
        fun s _ => (hsub s).finite).subset ?_
      rintro y ⟨hy, hyr⟩
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨s, hs, hys, hyr⟩
    have hA : {j | pat (eb α t) i j ∈ avoid eb α g t}.Finite :=
      (hAr.preimage (hpinj i).injOn).subset fun j hj => ⟨hj, hrow i j⟩
    obtain ⟨j, hj⟩ := hA.infinite_compl.nonempty
    exact ⟨pat (eb α t) i j, hν, ⟨hrow, hinj, hpinj, habove⟩, ⟨i, j, rfl⟩,
      by rw [hrow i j]; exact hi, hj⟩
  obtain ⟨-, -, ⟨i, j, hij⟩, -⟩ := Classical.choose_spec hex
  refine ⟨i, j, ?_⟩
  rw [Γ_eq]
  refine ⟨t + 1, ?_⟩
  show pat (eb α t) i j ∈ lists pat en eb α g (t + 1)
  rw [lists, dif_pos hex, hij]
  exact List.mem_append_right _ (List.mem_singleton_self _)

end Construction

/- ### No blue `K_{ω,ω}` -/

section KFreeSec

variable (Γ' : Grid → Set Grid)

def Adj (x y : Grid) : Prop := x ≠ y ∧ (y ∈ Γ' x ∨ x ∈ Γ' y)

variable {Γ'} (hup : ∀ x y, y ∈ Γ' x → row x < row y)
  (had : ∀ x x', x ≠ x' → (Γ' x ∩ Γ' x').Finite)
include hup had

theorem orient {x y : Grid} (h : Adj Γ' x y) :
    (y ∈ Γ' x ∧ row x < row y) ∨ (x ∈ Γ' y ∧ row y < row x) := by
  rcases h.2 with h | h
  · exact Or.inl ⟨h, hup _ _ h⟩
  · exact Or.inr ⟨h, hup _ _ h⟩

theorem side (A B : Set Grid) (hA : A.Infinite) (hAB : ∀ a ∈ A, ∀ b ∈ B, Adj Γ' a b) :
    ∃ a0, ∀ a ∈ A, a ≠ a0 → {b | b ∈ B ∧ ¬ row b < row a}.Finite := by
  classical
  let a0 := Function.argminOn row A hA.nonempty
  have ha0 : a0 ∈ A := Function.argminOn_mem row A hA.nonempty
  have hmin (a : Grid) (ha : a ∈ A) : row a0 ≤ row a := Function.argminOn_le row A ha
  have hsub : {b | b ∈ B ∧ a0 ∈ Γ' b}.Subsingleton := by
    rintro b1 ⟨hb1, h1⟩ b2 ⟨hb2, h2⟩
    by_contra hne
    apply hA
    have key (b : Grid) (hb : b ∈ B) (h : a0 ∈ Γ' b) (a : Grid) (ha : a ∈ A) : a ∈ Γ' b := by
      have hr : row b < row a := lt_of_lt_of_le (hup _ _ h) (hmin a ha)
      rcases orient hup had (hAB a ha b hb) with ⟨-, h'⟩ | ⟨h', -⟩
      · exact absurd h' (not_lt.mpr hr.le)
      · exact h'
    exact (had b1 b2 hne).subset fun a ha => ⟨key b1 hb1 h1 a ha, key b2 hb2 h2 a ha⟩
  refine ⟨a0, fun a ha hne => ((had a a0 hne).union hsub.finite).subset ?_⟩
  rintro b ⟨hb, hnlt⟩
  rcases orient hup had (hAB a ha b hb) with ⟨hba, -⟩ | ⟨-, hlt⟩
  · rcases orient hup had (hAB a0 ha0 b hb) with ⟨hb0, -⟩ | ⟨h0, -⟩
    · exact Or.inl ⟨hba, hb0⟩
    · exact Or.inr ⟨hb, h0⟩
  · exact absurd hlt hnlt

theorem no_K (A B : Set Grid) (hA : A.Infinite) (hB : B.Infinite)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, Adj Γ' a b) : False := by
  classical
  obtain ⟨a0, ha0⟩ := side hup had A B hA hAB
  obtain ⟨b0, hb0⟩ := side hup had B A hB fun b hb a ha =>
    ⟨(hAB a ha b hb).1.symm, (hAB a ha b hb).2.symm⟩
  have hA' : (A \ {a0}).Nonempty := (hA.sdiff (finite_singleton a0)).nonempty
  let a1 := Function.argminOn row (A \ {a0}) hA'
  have ha1 : a1 ∈ A \ {a0} := Function.argminOn_mem row _ hA'
  obtain ⟨b1, ⟨hb1B, hb1lt⟩, hb1ne⟩ :=
    ((hB.sdiff (ha0 a1 ha1.1 ha1.2)).sdiff (finite_singleton b0)).nonempty
  have hlt1 : row b1 < row a1 := by
    by_contra h; exact hb1lt ⟨hb1B, h⟩
  obtain ⟨a2, ⟨ha2A, ha2lt⟩, ha2ne⟩ :=
    ((hA.sdiff (hb0 b1 hb1B hb1ne)).sdiff (finite_singleton a0)).nonempty
  have hlt2 : row a2 < row b1 := by
    by_contra h; exact ha2lt ⟨ha2A, h⟩
  exact (not_lt.mpr (Function.argminOn_le row (A \ {a0}) ⟨ha2A, ha2ne⟩))
    (hlt2.trans hlt1)

end KFreeSec

end E597.CHside
