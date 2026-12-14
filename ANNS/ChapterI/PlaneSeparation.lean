module

public import ANNS.ChapterI.UnboundedRegion
public import ANNS.ChapterI.HypersurfaceSeparation
public import ANNS.ChapterI.LocalHyperplane
public import ANNS.ChapterI.SimplyConnectedSides

/-! # I.8.58. A locally flat compact plane curve separates inside from outside -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.Hypersurface

open Bornology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Set E}

/-- No choice of orientation or trivial normal bundle is supplied in the plane. -/
theorem LocalHyperplane.two_components (A : LocalHyperplane Y F)
    (hy : IsClosed Y) (hc : IsConnected Y) :
    Nat.card (ConnectedComponents ↥(Yᶜ))=2 := by
  obtain ⟨C⟩ := (A.atlas hy).coorientable
  exact (C.separation E hy hc).2 (rank_zero_iff.mpr
    (AlgebraicTopology.singularCohomology_positive_of_contractible E ℂ 1 one_ne_zero))

theorem LocalHyperplane.regions [Nontrivial E] (hd : 1 < Module.rank ℝ E)
    (A : LocalHyperplane Y F) (hy : IsCompact Y) (hc : IsConnected Y) :
    ∃ x ∈ Yᶜ,∃ y ∈ Yᶜ, Disjoint (connectedComponentIn Yᶜ x) (connectedComponentIn Yᶜ y) ∧
      Yᶜ=connectedComponentIn Yᶜ x ∪ connectedComponentIn Yᶜ y ∧
      IsBounded (connectedComponentIn Yᶜ x) ∧ ¬ IsBounded (connectedComponentIn Yᶜ y) :=
  inside_outside hd hy.isBounded (A.two_components hy.isClosed hc)

theorem plane_separation {C : Set (Fin 2 → ℝ)} (hC : IsCompact C)
    (hc : IsConnected C) (A : LocalHyperplane C ℝ) :
    Nat.card (ConnectedComponents ↥(Cᶜ))=2 ∧
    ∃ x ∈ Cᶜ,∃ y ∈ Cᶜ, Disjoint (connectedComponentIn Cᶜ x) (connectedComponentIn Cᶜ y) ∧
      Cᶜ=connectedComponentIn Cᶜ x ∪ connectedComponentIn Cᶜ y ∧
      IsBounded (connectedComponentIn Cᶜ x) ∧ ¬ IsBounded (connectedComponentIn Cᶜ y) := by
  refine ⟨A.two_components hC.isClosed hc,A.regions ?_ hC hc⟩
  rw [← Module.finrank_eq_rank]
  simp

end ANNS.Hypersurface
