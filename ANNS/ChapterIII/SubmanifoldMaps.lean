module

public import ANNS.ChapterIII.ComplexSubmanifold

/-! # ANNS III.2.7. Mapping property, purity and uniqueness of the induced atlas -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

namespace IsSubmanifold

variable (h : IsSubmanifold A S)

theorem regularAt_iff (f : Y → S) (y : Y) :
    B.RegularAt h.atlas f y ↔ B.RegularAt A (Subtype.val ∘ f) y := by
  refine ⟨fun hf ↦ (h.inclusion _).comp hf,fun hf ↦ ?_⟩
  let a := h.frame (f y)
  have hv := (coordinates (B.admits_chart y) a.admitted (B.mem y) a.mem).mp hf
  refine ⟨Topology.IsEmbedding.subtypeVal.continuousAt_iff.mpr hv.1,?_⟩
  exact ((first _ _).analyticAt _).comp hv.2

theorem regular_iff (f : Y → S) :
    B.Regular h.atlas f ↔ B.Regular A (Subtype.val ∘ f) :=
  forall_congr' (h.regularAt_iff f)

theorem pure_iff :
    h.atlas.Pure m ↔ ∀ p : S, ∃ r, Nonempty (Slice.Frame A p m r) := by
  constructor
  · intro hm p
    have ht : h.dim p = m := hm p
    exact ⟨h.codim p,⟨ht ▸ h.frame p⟩⟩
  · intro hs p
    obtain ⟨r,⟨a⟩⟩ := hs p
    exact (h.dimension_eq a a.here).1

theorem unique {C : Atlas S} (hc : ∀ p : S, ∃ m r, ∃ a : Slice.Frame A p m r,
    C.Admits a.inner) : C.Equivalent h.atlas := by
  constructor
  · intro p
    obtain ⟨m,r,a,ha⟩ := hc p
    exact (coordinates ha (h.admits a) a.here a.here).mpr (Chart.identity a.here)
  · intro p
    obtain ⟨m,r,a,ha⟩ := hc p
    exact (coordinates (h.admits a) ha a.here a.here).mpr (Chart.identity a.here)

end IsSubmanifold

end ANNS.ChapterIII.ComplexGeometry
