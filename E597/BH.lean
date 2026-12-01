module

public import E597.Basic

/-!
# `MAProp` implies `BHCross`

From `MA_{ℵ₁}` we derive the cross form of the Baumgartner–Hajnal partition theorem, so the main
theorem needs no hypothesis other than `MAProp`.

Proof: take the first `ω` points `A₀ = {a n}` of `S` and an uncountable `B₀ ⊆ S` above them.
Fix a nonprincipal ultrafilter `U` on `ℕ`. Each `b ∈ B₀` has a `U`-majority colour; uncountably
many share a colour `i`, with sets `Y b = {n | c (a n) b = i} ∈ U`. A Mathias-type ccc forcing
and `MAProp` give an infinite `A ⊆ ℕ` with `A \ Y b` finite for all these `b`; pigeonhole on
the finite exception sets finishes.
-/

@[expose] public section

open Set Cardinal Ordinal Filter
open scoped Cardinal Ordinal

namespace E597

theorem bounded_of_countable {T : Set W} (hT : T.Countable) : ∃ γ : W, ∀ t ∈ T, t ≤ γ := by
  by_contra! h
  exact not_countable_of_unbounded h hT

/-- Mathias-type conditions for a pseudo-intersection of the sets `Y j`. -/
def MPo (J : Type) (_Y : J → Set ℕ) : Type := Finset ℕ × Finset J

instance (J : Type) (Y : J → Set ℕ) : Preorder (MPo J Y) where
  le p q := q.1 ⊆ p.1 ∧ q.2 ⊆ p.2 ∧ ∀ m ∈ p.1, m ∉ q.1 → ∀ j ∈ q.2, m ∈ Y j
  le_refl p := ⟨subset_rfl, subset_rfl, fun _ h h' => absurd h h'⟩
  le_trans p q r hpq hqr := by
    refine ⟨hqr.1.trans hpq.1, hqr.2.1.trans hpq.2.1, fun m hm hmr j hj => ?_⟩
    by_cases hmq : m ∈ q.1
    · exact hqr.2.2 m hmq hmr j hj
    · exact hpq.2.2 m hm hmq j (hqr.2.1 hj)

theorem pseudo_intersection (hMA : MAProp) (J : Type) (hJ : #J ≤ ℵ_ 1) (Y : J → Set ℕ)
    (hY : ∀ j, Y j ∈ hyperfilter ℕ) : ∃ A : Set ℕ, A.Infinite ∧ ∀ j, (A \ Y j).Finite := by
  classical
  have hccc : CCC (MPo J Y) := by
    intro A hA
    refine (mapsTo_image (fun p : MPo J Y => p.1) A).countable_of_injOn ?_ (Set.to_countable _)
    intro p hp q hq hpq
    have hpq' : p.1 = q.1 := hpq
    by_contra hne
    apply hA hp hq hne
    refine ⟨(p.1, p.2 ∪ q.2), ⟨subset_rfl, Finset.subset_union_left, fun m hm h => absurd hm h⟩,
      ⟨?_, Finset.subset_union_right, fun m hm h => absurd (hpq' ▸ hm) h⟩⟩
    exact fun x hx => (hpq'.symm ▸ hx : x ∈ p.1)
  have hI : #(J ⊕ ℕ) ≤ ℵ_ 1 := by
    rw [mk_sum, Cardinal.lift_id, Cardinal.lift_id, mk_nat]
    exact add_le_of_le (aleph0_le_aleph 1) hJ (aleph0_le_aleph 1)
  let D : J ⊕ ℕ → Set (MPo J Y) := fun i => match i with
    | .inl j => {p | j ∈ p.2}
    | .inr n => {p | ∃ m ∈ p.1, n ≤ m}
  have hD : ∀ i, ∀ p, ∃ q ∈ D i, q ≤ p := by
    rintro (j | n) p
    · exact ⟨(p.1, insert j p.2), Finset.mem_insert_self _ _,
        subset_rfl, Finset.subset_insert _ _, fun m hm h => absurd hm h⟩
    · have hT : (⋂ j ∈ p.2, Y j) ∈ hyperfilter ℕ := (biInter_finset_mem p.2).mpr fun j _ => hY j
      have hTinf : (⋂ j ∈ p.2, Y j).Infinite := fun hf => notMem_hyperfilter_of_finite hf hT
      obtain ⟨m, hmT, hnm'⟩ := Set.Infinite.exists_gt hTinf n
      have hnm : n ≤ m := hnm'.le
      refine ⟨(insert m p.1, p.2), ⟨m, Finset.mem_insert_self _ _, hnm⟩,
        Finset.subset_insert _ _, subset_rfl, fun m' hm' hm'p j hj => ?_⟩
      rcases Finset.mem_insert.mp hm' with rfl | h
      · exact mem_iInter₂.mp hmT j hj
      · exact absurd h hm'p
  obtain ⟨F, hFp, hFD⟩ := hMA (MPo J Y) ⟨(∅, ∅)⟩ hccc (J ⊕ ℕ) hI D hD
  refine ⟨⋃ p ∈ F, (p.1 : Set ℕ), ?_, fun j => ?_⟩
  · refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ => ?_
    obtain ⟨p, hpF, m, hm, hnm⟩ := hFD (.inr (M + 1))
    have := hM (mem_iUnion₂.mpr ⟨p, hpF, hm⟩)
    omega
  · obtain ⟨p0, hp0F, hjp0⟩ := hFD (.inl j)
    refine (p0.1.finite_toSet).subset fun m ⟨hm, hmY⟩ => ?_
    obtain ⟨p, hpF, hmp⟩ := mem_iUnion₂.mp hm
    by_cases hpp : p = p0
    · exact hpp ▸ hmp
    · by_contra hm0
      obtain ⟨r, hrp, hrp0⟩ := hFp hpF hp0F hpp
      exact hmY (hrp0.2.2 m (hrp.1 hmp) hm0 j hjp0)

theorem bhCross_of_ma (hMA : MAProp) : BHCross := by
  classical
  intro S hS C _ c
  have hSinf : S.Infinite := fun h => hS h.countable
  let a : ℕ → W := fun n => (hSinf.natEmbedding S n).1
  have ainj : Function.Injective a := fun _ _ h =>
    (hSinf.natEmbedding S).injective (Subtype.ext h)
  have aS (n : ℕ) : a n ∈ S := (hSinf.natEmbedding S n).2
  obtain ⟨γ, hγ⟩ := bounded_of_countable (countable_range a)
  have hB0 : ¬ (S \ Iic γ).Countable := fun h =>
    hS ((h.union (countable_Iic γ)).mono fun x hx => by
      by_cases hxγ : x ∈ Iic γ
      · exact Or.inr hxγ
      · exact Or.inl ⟨hx, hxγ⟩)
  have hcls (b : W) : ∃ i : C, {n | c (a n) b = i} ∈ hyperfilter ℕ := by
    obtain ⟨i, hi⟩ := (Ultrafilter.map (fun n => c (a n) b) (hyperfilter ℕ)).eq_pure_of_finite
    have : ({i} : Set C) ∈ Ultrafilter.map (fun n => c (a n) b) (hyperfilter ℕ) := by
      rw [hi]; exact Ultrafilter.mem_pure.mpr rfl
    exact ⟨i, Ultrafilter.mem_map.mp this⟩
  choose col hcol using hcls
  have : Countable C := Finite.to_countable
  obtain ⟨B1, h1, hB1, hconst⟩ := refine_const hB0 col
  obtain ⟨b1, hb1, -⟩ := exists_two hB1
  set i := col b1
  let Y : B1 → Set ℕ := fun b => {n | c (a n) b.1 = i}
  have hY (b : B1) : Y b ∈ hyperfilter ℕ := by
    have := hcol b.1
    rwa [hconst b.1 b.2 b1 hb1] at this
  have hJ : #B1 ≤ ℵ_ 1 := mk_W ▸ mk_set_le B1
  obtain ⟨A, hAinf, hAfin⟩ := pseudo_intersection hMA B1 hJ Y hY
  let f : W → Finset ℕ := fun b => if h : b ∈ B1 then (hAfin ⟨b, h⟩).toFinset else ∅
  obtain ⟨B2, h2, hB2, hconst2⟩ := refine_const hB1 f
  obtain ⟨b2, hb2, -⟩ := exists_two hB2
  let A' : Set ℕ := A \ ↑(f b2)
  have hA'inf : A'.Infinite := hAinf.sdiff (f b2).finite_toSet
  refine ⟨i, a '' A', B2, ?_, h2.trans (h1.trans sdiff_subset), hA'inf.image ainj.injOn,
    fun h => hB2 h.countable, ?_⟩
  · rintro _ ⟨n, -, rfl⟩; exact aS n
  · rintro _ ⟨n, ⟨hnA, hnE⟩, rfl⟩ b hb
    have hbB1 : b ∈ B1 := h2 hb
    refine ⟨lt_of_le_of_lt (hγ _ ⟨n, rfl⟩) (not_le.mp (h1 hbB1).2), ?_⟩
    rw [hconst2 b2 hb2 b hb] at hnE
    simp only [f, dif_pos hbB1, Finite.coe_toFinset] at hnE
    by_contra hne
    exact hnE ⟨hnA, hne⟩

end E597
