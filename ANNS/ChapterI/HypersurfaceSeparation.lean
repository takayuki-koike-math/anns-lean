module

public import ANNS.ChapterI.NormalCoorientation
public import ANNS.ChapterI.CoorientedSeparation

/-! # I.8.56. The separation theorem for a trivial normal line -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

open scoped ContDiff Manifold
set_option synthInstance.maxHeartbeats 400000
namespace ANNS.Hypersurface

open NativeIdentityCanonical NativeOpenFlat

variable (E : Type*) {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]


include E in
/-- In centered adapted coordinates a trivial normal line is a nowhere-zero normal
component transforming by the transverse derivative. The actual connected components
of the open complement are counted, without a finiteness hypothesis on the ambient space. -/
theorem NormalFrame.separation [ConnectedSpace M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Y : Set M} (A : NormalFrame Y F) (hy : IsClosed Y) (hc : IsConnected Y) :
    (IsConnected Yᶜ ∨ Nat.card (ConnectedComponents ↥(Yᶜ))=2) ∧
    (FirstBettiZero M → Nat.card (ConnectedComponents ↥(Yᶜ))=2) :=
  A.coorientation.separation E hy hc

include E in
theorem NormalFrame.two_regions [ConnectedSpace M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Y : Set M} (A : NormalFrame Y F) (hy : IsClosed Y) (hc : IsConnected Y)
    (h : FirstBettiZero M) :
    ∃ x ∈ Yᶜ,∃ y ∈ Yᶜ, Disjoint (connectedComponentIn Yᶜ x) (connectedComponentIn Yᶜ y) ∧
      Yᶜ=connectedComponentIn Yᶜ x ∪ connectedComponentIn Yᶜ y :=
  split_of_two ((A.separation E hy hc).2 h)

end ANNS.Hypersurface
