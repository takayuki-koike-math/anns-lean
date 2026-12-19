module

public import ANNS.ChapterIII.DolbeaultLFChange
public import ANNS.ChapterIII.DolbeaultContinuousMap
public import ANNS.ChapterIII.DolbeaultTransport

/-! # ANNS III.2.115. The topological groups, canonical quotient maps and Hausdorff criteria -/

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


open ANNS.SmoothFunctions
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace FormTopology
open Positivity Set.powersetCard Topology

namespace Cover
variable (C : Cover P) (p q : ℕ)

open ANNS.NonnegativeCohomology DolbeaultQuotient

abbrev topDol := DolbeaultQuotient.Group (C.differential p) (C.differential_sq p) q

theorem hausdorff_zero : T2Space (C.topDol p 0) :=
  t2_zero _ _

theorem hausdorff_succ :
    T2Space (C.topDol p (q+1)) ↔
      IsClosed ((C.differential p q).range : Set (C.Global p (q+1))) :=
  t2_succ _ _ q

theorem finite_hausdorff [hf : FiniteDimensional ℂ (C.topDol p q)] :
    T2Space (C.topDol p q) := by
  cases q with
  | zero => exact C.hausdorff_zero p
  | succ q =>
    let : FiniteDimensional ℂ (TopologicalCohomology.Cohomology
      (C.differential p q) (C.differential p (q+1)) (C.differential_sq p q)) := hf
    exact TopologicalCohomology.finite_cohomology_t2
      (C.differential p q) (C.differential p (q+1)) (C.differential_sq p q)

variable [T2Space X] (K : CompactExhaustion X)

abbrev dCompact (q : ℕ) := C.differentialC p q K

theorem sqCompact (q : ℕ) : (C.dCompact p K (q+1)).comp (C.dCompact p K q) = 0 :=
  C.differentialC_sq p q K

abbrev topDolC := DolbeaultQuotient.Group (C.dCompact p K) (C.sqCompact p K) q

theorem hausdorff_zeroC : T2Space (C.topDolC p 0 K) :=
  t2_zero _ _

theorem hausdorff_succC : T2Space (C.topDolC p (q+1) K) ↔
    IsClosed ((C.dCompact p K q).range : Set (C.LF p (q+1) K)) :=
  t2_succ _ _ q

def discardCL : C.topDolC p q K →L[ℂ] C.topDol p q :=
  mapCL (C.dCompact p K) (C.sqCompact p K) (C.differential p) (C.differential_sq p)
    (fun j ↦ C.into p j K) (fun j ↦ C.differentialC_forget p j K) q

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
