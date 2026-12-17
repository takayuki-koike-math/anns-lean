module

public import ANNS.ChapterIII.BundleOpenSections
public import ANNS.ChapterII.GeometricDescentNativeClassification

/-! # ANNS III.2.12. A holomorphic structure on the actual vector bundle of I.7.35 -/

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

open RankDescent ANNS.ChapterII.Ringed.Descent.Frame
open ANNS.ChapterII.Ringed.InternalHom (space)

namespace Gluing

variable (C : RankDescent.Cocycle (space A.functions) r)

def atlas : CousinData.Atlas C.I X (TotalSpace (H r) (Fiber C))
    (ComplexGL r) (H r) (π (H r) (Fiber C)) :=
  ((GeometricDescent.datum C).bundle (H r)).atlas

theorem transitions : Transitions A (atlas C) :=
  transitions_iff.mpr
    (GeometricDescent.Local.regular_cocycle (B := A.functions) (local_functions A) C)

theorem linear (i : C.I) : ((atlas C).trivialization i).IsLinear ℂ := by
  change ((core C).localTriv i).IsLinear ℂ
  infer_instance

def bundle : Presentation A (Fiber C) r :=
  Presentation.ofTransitions (transitions C) (linear C)

def charts : Charts C (bundle C).predicate where
  e i := (bundle C).basis i
  coord _ _ _ := rfl

theorem manifold [T2Space X] [SecondCountableTopology X] :
    IsComplexManifold (bundle C).total.object :=
  (bundle C).manifold

theorem projection : (bundle C).total.Regular A (π (H r) (Fiber C)) :=
  (bundle C).projection

theorem transition (i j : C.I) (x : X) (hi : x ∈ C.U i) (hj : x ∈ C.U j) (v : H r) :
    (bundle C).e i (((bundle C).e j).toOpenPartialHomeomorph.symm (x,v)) =
      (x,(evaluateOn A.functions (C.matrix i j) x).val *ᵥ v) :=
  (atlas C).transition_formula i j x hi hj v

end Gluing

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
