module

public import ANNS.ChapterIII.FlatSectionCriterion

/-! # ANNS III.2.126. The sheaf used in the comparison has exactly the original flat sections -/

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
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
open Dolbeault
set_option maxHeartbeats 1300000


def zeroPieces (P : Presentation A V r) (U : Opens X) : Pieces P U 0 ≃ P.Form U 0 0 where
  toFun v := v 0
  invFun v i := by rw [show i = 0 from Fin.ext (by omega)]; exact v
  left_inv v := funext fun i ↦ by fin_cases i; rfl
  right_inv _ := rfl

theorem zero_assemble (v : Pieces P U 0) :
    assemble P U 0 v = P.asMixed U 0 0 (zeroPieces P U v) := by
  rw [open_sum,Fin.sum_univ_one]
  rfl

abbrev Parallel (P : Presentation A V r) (U : Opens X) :=
  {s : P.SmoothSection U // LocallyParallel (P := P) s.val}

def parallelEquiv (g : Fundamental.Metric b) (u : P.IsUnitaryFlat) (U : Opens X) :
    LinearMap.ker (differential u.metric U 0) ≃ Parallel P U := by
  let e := (zeroPieces P U).trans (P.smoothEquiv U).symm
  refine e.subtypeEquiv fun v ↦ ?_
  change differential u.metric U 0 v = 0 ↔
    LocallyParallel (P := P) ((P.smoothEquiv U).symm (zeroPieces P U v)).val
  rw [parallel_iff g u,Equiv.apply_symm_apply,← zero_assemble,
    ← assemble_d,← map_zero (assemble P U (0+1)),assemble_injective.eq_iff]

variable [T2Space X] [SigmaCompactSpace X]

def parallelSections (U : Opens X) :
    (flatVector u b).obj.obj (Opposite.op U) ≃ Parallel P U :=
  (flatSections u b U).toEquiv.trans (parallelEquiv g u U)

theorem parallelSections_value (s : (flatVector u b).obj.obj (Opposite.op U)) :
    P.Represents (parallelSections g u U s).val.val ((flatSections u b U s).val 0) :=
  (P.form_to_smooth ((flatSections u b U s).val 0)).choose_spec.1

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
