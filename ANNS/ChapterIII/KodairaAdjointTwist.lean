module

public import ANNS.ChapterIII.CanonicalSheaf
public import ANNS.ChapterIII.LineBundleOperations

/-! # ANNS III.2.136. The inverse canonical twist and its cancellation on sheaves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type} 


open Tangent

variable (b : A.Pure n) (M : HolBundle.Object A 1)

def adjointTwist : HolBundle.Object A 1 :=
  HolBundle.Line.tensor M (HolBundle.Line.dual (canonical b))

theorem adjoint_class :
    HolBundle.Line.cl (adjointTwist b M) =
      HolBundle.Line.cl M - HolBundle.Line.cl (canonical b) := by
  rw [adjointTwist,HolBundle.Line.tensor_class,HolBundle.Line.dual_class,sub_eq_add_neg]

theorem cancellation :
    HolBundle.Isomorphic (HolBundle.Line.tensor (canonical b) (adjointTwist b M)) M := by
  rw [← HolBundle.Line.eq_iff,HolBundle.Line.tensor_class,adjoint_class]
  abel

def adjointIso : omegaWith b n (adjointTwist b M) ≅ M.sheaf :=
  (omegaTensor b n (adjointTwist b M)).symm ≪≫
    (Modules.tensor (adjointTwist b M).sheaf).mapIso (canonicalIso b).symm ≪≫
    Tensor.iso (canonical b).data (adjointTwist b M).data ≪≫
    Presentation.sheafIso _ _ (cancellation b M).some
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
