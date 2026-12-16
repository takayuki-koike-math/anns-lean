module

public import ANNS.ChapterII.ClosedGermGluing

/-! # ANNS II.3.62(ii). Closed sets and sections on neighborhoods -/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace ANNS.ChapterII

universe u v w

namespace GermRule

variable {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
    {T : X → Type v} {ι : Type w} {K : Set X}

theorem shrink_cover (hK : IsClosed K) (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : K ⊆ ⋃ i, U i) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ K ⊆ ⋃ i, V i ∧ LocallyFinite V ∧
      ∀ i, closure (V i) ⊆ U i := by
  obtain ⟨W,hw,hc',hl,hs⟩ := precise_refinement_set hK U ho hc
  obtain ⟨V,hc'',hv,ht⟩ := exists_subset_iUnion_closure_subset hK hw
    (fun x _ ↦ hl.point_finite x) hc'
  exact ⟨V,hv,hc'',hl.subset (fun i ↦ subset_closure.trans (ht i)),
    fun i ↦ (ht i).trans (hs i)⟩

variable {P : GermRule X T} {s : ∀ x, T x}

/-- A family locally represented along a closed set admits one representative
on a neighborhood. Shrink the cover first. At x all branches whose shrunken
open sets accumulate at x agree in a common neighborhood of x. -/
theorem Along.extend (h : P.Along K s) (hK : IsClosed K) :
    ∃ t, (∀ x ∈ K, P.valid x t) ∧ ∀ x ∈ K, t x = s x := by
  classical
  have h₀ (x : K) : ∃ r, P.valid x.val r ∧ ∀ᶠ y in 𝓝 x.val, y ∈ K → r y = s y :=
    h x.val x.property
  choose r hr he using h₀
  have h₁ (x : K) : ∃ U : Set X, x.val ∈ U ∧ IsOpen U ∧
      ∀ y ∈ U, P.valid y (r x) ∧ (y ∈ K → r x y = s y) := by
    obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp ((P.open_valid (hr x)).and (he x))
    exact ⟨U,hx,ho,fun _ hy ↦ hu hy⟩
  choose U hx ho hu using h₁
  obtain ⟨V,hv,hc,hl,hs⟩ := shrink_cover hK U ho
    (fun x h ↦ mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩)
  let t : ∀ x, T x := fun y ↦ if h : ∃ i, y ∈ V i then r h.choose y else s y
  have eq (y : X) (hy : y ∈ K) : t y = s y := by
    have m := mem_iUnion.mp (hc hy)
    dsimp only [t]
    rw [dite_eq_left m]
    exact (hu _ _ (hs _ (subset_closure m.choose_spec))).2 hy
  refine ⟨t,?_,eq⟩
  intro x hxx
  let i : K := ⟨x,hxx⟩
  have ha : ∀ᶠ y in 𝓝 x, ∀ j ∈ {j | x ∈ closure (V j)}, r i y = r j y := by
    apply (hl.closure.point_finite x).eventually_all.mpr
    intro j hj
    obtain ⟨hp,hq⟩ := hu j x (hs j hj)
    exact P.unique (hr i) hp (((he i).self_of_nhds hxx).trans (hq hxx).symm)
  apply P.congr (hr i)
  filter_upwards [ha,hl.closure.eventually_subset (fun _ ↦ isClosed_closure) x,
    (isOpen_iUnion hv).mem_nhds (hc hxx)] with y hy hy' hym
  have m := mem_iUnion.mp hym
  dsimp only [t]
  rw [dite_eq_left m]
  exact hy _ (hy' (subset_closure m.choose_spec))

end GermRule

end ANNS.ChapterII
