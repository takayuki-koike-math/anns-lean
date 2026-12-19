module

public import ANNS.ChapterIII.DifferenceOfCurrents
public import ANNS.ChapterIII.SingularCurrentOrder

/-! # ANNS III.2.113. In display coordinates iΘ minus εω is a positive matrix current -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

open Plurisubharmonic Plurisubharmonic.Representation
open Bidegree.MeasureCoefficients Positivity Hypersurface

variable {ε : X → ℝ} (s : P.SingularMetric)

theorem lowerMatrix_continuous (hc : Continuous ε) (a : P.Display) :
    ContinuousOn (lowerMatrix g ε a) a.domain := by
  intro z hz
  have ht : ContinuousAt (ε ∘ a.e.symm) z :=
    hc.continuousAt.comp (a.e.continuousOn_symm.continuousAt (a.e.open_target.mem_nhds hz.1))
  have hm : ContinuousAt (a.baseMetric g).m z := by
    exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      ((a.baseMetric g).smooth z hz i j).continuousAt
  exact ((Complex.continuous_ofReal.continuousAt.comp ht).smul hm).continuousWithinAt

theorem lower_current_criterion (hc : Continuous ε) (hp : ∀ x,0 ≤ ε x)
    (a : P.Display) (hn : 1 ≤ a.dim) :
    SemipositiveCurrent (Positivity.split hn) singleRow
      (entries (regular MeasureTheory.volume a.domain (lift (s.weight a ∘ a.e.symm))) -
        regularMatrix MeasureTheory.volume a.domain (lowerMatrix g ε a)) ↔
      TraceLower a.domain (s.weight a ∘ a.e.symm) (lowerTrace g ε a) :=
  difference_criterion (s.local_L1 a) (lowerMatrix_continuous g hc a)
    (fun _ hz ↦ lowerMatrix_pos g hp a hz) hn

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
