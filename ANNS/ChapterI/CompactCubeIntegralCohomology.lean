module

public import ANNS.ChapterI.StandardCubeCurrentClasses
public import ANNS.ChapterI.StandardCubeCohomology

/-! # The compact cube cohomology isomorphism is ordinary integration

This compares the previously proved recursive quotient isomorphism, rather
than merely constructing another nonzero functional. The formula holds for
every complete complex normed coefficient space and in dimension zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.CompactCube
open CompactDeRham

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]

theorem topEquiv_classOf_integral : ∀ (n : ℕ) (η : cycles (F := F) (domain n) n),
    topEquiv F n (classOf (domain n) n η)=Coefficients.integralCLM F n η.val
  | 0,η => rfl
  | n+1,η => by
    change topEquiv F n
      (classOf (domain n) n (CompactCylinder.integrateCycles (domain n) n η))=_
    rw [topEquiv_classOf_integral]
    rfl

theorem standardTopEquiv_classOf_integralCLM (n : ℕ)
    (η : cycles (F := F) (standardDomain n) n) :
    standardTopEquiv F n (classOf (standardDomain n) n η)=standardIntegralCLM F n η.val := by
  change topEquiv F n (classOf (domain n) n
    (CompactFormPullback.pullbackCycles (domain n) (standardDomain n)
      (coordinateEquiv n).toHomeomorph (coordinateEquiv n).contDiff
      (fun x ↦ (coordinates_mem n x).symm) n η))=_
  rw [topEquiv_classOf_integral]
  rfl

theorem standardTopEquiv_classOf_integral (n : ℕ)
    (η : cycles (F := F) (standardDomain n) n) :
    standardTopEquiv F n (classOf (standardDomain n) n η)=
      ∫ x : Fin n → ℝ,η.val x (Pi.basisFun ℝ (Fin n)) := by
  rw [standardTopEquiv_classOf_integralCLM,standardIntegralCLM_eq_integral]

end ANNS.CompactCube
