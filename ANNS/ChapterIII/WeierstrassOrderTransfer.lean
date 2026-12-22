module

public import ANNS.ChapterIII.WeierstrassOrderTests

/-! # Relative refinement by testing only the other side in finite simplex coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Triangulation X ι} {V : Triangulation X (Finset ι)} {e : Y → X} {R : Y → Y → Prop}

/-- On the given side the simplex coordinates are the independent variables.
For a second side one tests only comparisons, on each open face of the first. -/
def OrderTransfer (T : Triangulation X ι) (e : Y → X) (R : Y → Y → Prop) : Prop :=
  ∃ s : Finset ι, (∀ u, e u ∈ core T s) ∧
    ∀ u, Rule (coords T s (e u)) (fun p q => ∀ x y, coords T s (e x) = p →
      coords T s (e y) = q → Shared T (e x) (e y) → R x y)

theorem OrderTransfer.refine [CompactSpace Y] (h : OrderTransfer T e R)
    (he : IsEmbedding e) (ht : OnFaces T (range e)) (hv : Nested.Subdivides T V) :
    ∃ κ : Type, ∃ W : Triangulation Y κ, ∀ {x y}, Shared W x y → Shared V (e x) (e y) ∧ R x y := by
  obtain ⟨s,hs,hr⟩ := h
  let j (u : Y) : core T s := ⟨e u,hs u⟩
  let f (u : Y) := coords T s (e u)
  have hj : IsEmbedding j :=
    IsEmbedding.of_comp (he.continuous.subtype_mk _) continuous_subtypeVal he
  have hf : IsEmbedding f := (core_embedding T s).isEmbedding.comp hj
  let P (p q : ↥s → ℝ) := OrderTests p q ∧
    ∀ x y, f x = p → f y = q → Shared T (e x) (e y) → R x y
  have hp (x : Y) : Rule (f x) P := (order_tests s _).and (hr x)
  apply compact_model_cells hf (isCompact_range hf.continuous) hp
  · rintro _ q h' ⟨u,rfl⟩
    obtain ⟨z,hz,hu⟩ := OrderTests.range (x := j u) h'.1
    obtain ⟨v,hv⟩ := ht.shared hu (mem_range_self u)
    exact ⟨v,(congrArg (coords T s) hv).trans hz⟩
  intro x y h'
  have e' := (OrderTests.lift (x := j x) (y := j y) h'.1).subdivision hv
  exact ⟨e',h'.2 x y rfl rfl (hv.shared e')⟩

theorem transfer_trivial [CompactSpace Y] (T : Triangulation X ι) (he : Continuous e)
    (h : ∀ x y, Shared T (e x) (e y) → R x y) : OrderTransfer T e R := by
  obtain ⟨s,hs⟩ := core_around T (isCompact_range he)
  exact ⟨s,fun u => interior_subset (hs (mem_range_self u)),fun _ =>
    Rule.trivialRule (fun _ _ x y _ _ => h x y)⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
