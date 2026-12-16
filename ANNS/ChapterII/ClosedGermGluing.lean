module

public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Compactness.Paracompact

/-! # ANNS II.3.62–63. Gluing sections of germs over locally finite closed families -/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace ANNS.ChapterII

universe u v w

/-- A rule for local sections of a family of fibres. Values away from the
point have no significance once the section is fixed near that point. -/
structure GermRule (X : Type u) [TopologicalSpace X] (T : X → Type v) where
  valid : X → (∀ x, T x) → Prop
  congr : ∀ {x s t}, valid x s → (∀ᶠ y in 𝓝 x, s y = t y) → valid x t
  open_valid : ∀ {x s}, valid x s → ∀ᶠ y in 𝓝 x, valid y s
  unique : ∀ {x s t}, valid x s → valid x t → s x = t x → ∀ᶠ y in 𝓝 x, s y = t y

namespace GermRule
variable {X : Type u} [TopologicalSpace X] {T : X → Type v} (P : GermRule X T)
    {ι : Type w} {K : Set X} {s : ∀ x, T x}

def Along (K : Set X) (s : ∀ x, T x) : Prop :=
  ∀ x ∈ K, ∃ r, P.valid x r ∧ ∀ᶠ y in 𝓝 x, y ∈ K → r y = s y

theorem along_of_valid (h : ∀ x ∈ K, P.valid x s) : P.Along K s :=
  fun x hx ↦ ⟨s,h x hx,Eventually.of_forall fun _ _ ↦ rfl⟩

theorem Along.restrict {P : GermRule X T} {L : Set X} {r : ∀ x, T x}
    (h : P.Along K s) (hl : L ⊆ K) (he : ∀ x ∈ L, s x = r x) : P.Along L r := by
  intro x hx
  obtain ⟨t,ht,hu⟩ := h x (hl hx)
  refine ⟨t,ht,?_⟩
  filter_upwards [hu] with y hy h
  exact (hy (hl h)).trans (he y h)

/-- Sections along a locally finite closed cover that agree as fibres
are automatically sections along the union. -/
theorem along_iUnion (D : ι → Set X) (hc : ∀ i, IsClosed (D i)) (hl : LocallyFinite D)
    (h : ∀ i, P.Along (D i) s) : P.Along (⋃ i, D i) s := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨r,hr,hri⟩ := h i x hi
  have hrx : r x = s x := hri.self_of_nhds hi
  have ha : ∀ᶠ y in 𝓝 x, ∀ j ∈ {j | x ∈ D j}, y ∈ D j → r y = s y := by
    apply (hl.point_finite x).eventually_all.mpr
    intro j hj
    obtain ⟨t,ht,htj⟩ := h j x hj
    filter_upwards [P.unique hr ht (hrx.trans (htj.self_of_nhds hj).symm),htj] with y e hy h
    exact e.trans (hy h)
  refine ⟨r,hr,?_⟩
  filter_upwards [ha,hl.eventually_subset hc x] with y hy hs h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  exact hy j (hs hj) hj

end GermRule

end ANNS.ChapterII
