module

public import ANNS.ChapterIII.MixedTestFibers

/-! # ANNS III.2.18. The restriction of a current is adjoint to extension of its tests. -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector TensorProduct

namespace Tangent

open HolBundle.Presentation Bidegree Bidegree.WithFrame
variable {A : Atlas X} (h : A.Pure n) {x : X} {p r : ℕ}

open scoped ZeroObject

variable (p q : ℕ) (E : Object A r) [T2Space X] [SecondCountableTopology X]

def currentIso (hp : p ≤ n) (hq : q ≤ n) :
    currents h p q E ≅ (testFrames h p q E).currentSheaf :=
  eqToIso (currents_eq h p q E hp hq)

def currentEquiv (hp : p ≤ n) (hq : q ≤ n) (U : Opens X) :
    (currents h p q E).obj.obj (op U) ≃ₗ[ℂ]
      (testFrames h p q E).currentSheaf.obj.obj (op U) :=
  (((sheafToPresheaf _ _).mapIso (currentIso h p q E hp hq)).app (op U)).toLinearEquiv

theorem currentEquiv_restrict (hp : p ≤ n) (hq : q ≤ n) {U T : Opens X} (i : T ≤ U)
    (v : (currents h p q E).obj.obj (op U)) :
    currentEquiv h p q E hp hq T ((currents h p q E).obj.map (homOfLE i).op v) =
      (testFrames h p q E).currentSheaf.obj.map (homOfLE i).op
        (currentEquiv h p q E hp hq U v) :=
  ConcreteCategory.congr_hom
    ((currentIso h p q E hp hq).hom.hom.naturality (homOfLE i).op) v

end Tangent


end ANNS.ChapterIII.ComplexGeometry
