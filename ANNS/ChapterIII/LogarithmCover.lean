module

public import ANNS.ChapterIII.FrameUnits
public import ANNS.ChapterIII.RegularLogarithm
public import ANNS.ChapterII.ParacompactLift

/-! # ANNS III.2.22. A logarithm cochain without a choice of triangulation -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (L : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence
attribute [local instance] OrderedCech.has_ext

/-- II.3.86 on the coordinate cocycle eₖ = gⱼₖ eⱼ. -/
def c1 [T2Space X] [ParacompactSpace X] : Hs (GX X ℤ) 2 :=
  ContinuousAtlas.chern (X := X) L.frameCocycle

abbrev frameOpens : L.Display → Opens X :=
  ContinuousAtlas.opens (X := X) L.frameCocycle

abbrev frameEdges : Comparison.A (units X) L.frameOpens 1 :=
  ContinuousAtlas.edges (X := X) L.frameCocycle

theorem frame_total : iSup L.frameOpens = ⊤ :=
  ContinuousAtlas.total (X := X) L.frameCocycle

theorem frame_closed : Comparison.d (units X) L.frameOpens 1 L.frameEdges = 0 :=
  ContinuousAtlas.closed (X := X) L.frameCocycle

structure LogCover where
  I : Type
  W : I → Opens X
  total : iSup W = ⊤
  refine : Refinement L.frameOpens W
  logs : Comparison.A (scalars X) W 1
  lift_exp : cm W (exponential X) 1 logs =
    OrderedCech.pull (units X).obj refine 1 L.frameEdges

/-- Apply II.3.79(iii) to the exponential epimorphism of II.3.86. -/
theorem logarithms [T2Space X] [ParacompactSpace X] : Nonempty L.LogCover := by
  have : Epi (exponential X) := exp_epi X
  obtain ⟨ι,W,hW,r,f,hf⟩ := refine_lift (exponential X) L.frame_total L.frameEdges
  exact ⟨ι,W,hW,r,f,hf⟩


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
