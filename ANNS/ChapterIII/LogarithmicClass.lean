module

public import ANNS.ChapterIII.LogarithmCover

/-! # ANNS III.2.22. The integer two-cocycle in II.3.86 on the lifted cover -/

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

namespace LogCover

variable {L} (C : L.LogCover)

def unitsCochain : Comparison.A (units X) C.W 1 :=
  OrderedCech.pull (units X).obj C.refine 1 L.frameEdges

theorem units_closed : Comparison.d (units X) C.W 1 C.unitsCochain = 0 := by
  rw [unitsCochain,d_pull,L.frame_closed,map_zero]

variable [T2Space X] [ParacompactSpace X]

theorem c1_refine :
    firstChern C.total C.unitsCochain C.units_closed = L.c1 :=
  firstChern_refine L.frame_total C.total C.refine L.frameEdges L.frame_closed

theorem c1_log :
    ∃ (z : Comparison.A (GX X ℤ) C.W 2) (hz : Comparison.d (GX X ℤ) C.W 2 z = 0),
      cm C.W (incl X) 2 z = Comparison.d (scalars X) C.W 1 C.logs ∧
        kappa (GX X ℤ) 2 C.total (cl z hz) = L.c1 := by
  obtain ⟨a,ha,he,hc⟩ := firstChern_log C.total C.unitsCochain C.units_closed C.logs C.lift_exp
  exact ⟨a,ha,he,hc.trans C.c1_refine⟩

end LogCover


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
