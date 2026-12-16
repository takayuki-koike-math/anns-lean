module

public import ANNS.ChapterII.FaceNeighborhoodSingular
public import ANNS.ChapterII.CechBaseLaws

/-! # ANNS II.3.117. Both the global Čech and the derived restriction are invertible with the prescribed inverse. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood.StrongRetraction

open ANNS.SimplicialStars ANNS.AlgebraicTopology
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open SingularEdge BaseMap
attribute [local instance] has_ext enough
universe u v
variable {X : Type u} [TopologicalSpace X] {Z V : Set X}
    (r : StrongRetraction Z V) (G : Type u) [AddCommGroup G] (q : ℕ)

theorem pull_id {A : TopCat.{u}} (x : Hs (GX A G) q) :
    pullConstant (𝟙 A) G q x = x := by
  have h : constant (𝟙 A) G = identity (GX A G) := by ext V s; rfl
  rw [pullConstant,h,pullSheaf_id]

theorem pull_comp {A B D : TopCat.{u}} (f : B ⟶ A) (g : D ⟶ B) (x : Hs (GX A G) q) :
    pullConstant (g ≫ f) G q x = pullConstant g G q (pullConstant f G q x) := by
  have h : constant (g ≫ f) G = BaseMap.compose f (constant f G) g (constant g G) := by
    ext W s; rfl
  rw [pullConstant,h,pullSheaf_comp]

theorem right_inverse (x : Hs (GX (TopCat.of Z) G) q) :
    pullConstant r.i G q (pullConstant r.p G q x) = x := by
  rw [← pull_comp,i_p,pull_id]

variable [T2Space V] [ParacompactSpace V] (hV : LocallyContractibleSpace V)

def cech : Global (GX (TopCat.of V) G) q ≃+ Global (GX (TopCat.of Z) G) q where
  toFun := globalPull r.i G q
  invFun := globalPull r.p G q
  left_inv x := by
    rw [← globalPull_comp,homotopy hV r.p_i,globalPull_id]
  right_inv x := by rw [← globalPull_comp,i_p,globalPull_id]
  map_add' _ _ := map_add (globalPull r.i G q).hom _ _

def sheaf : Hs (GX (TopCat.of V) G) q ≃+ Hs (GX (TopCat.of Z) G) q where
  toFun := pullConstant r.i G q
  map_add' _ _ := map_add (pullConstant r.i G q) _ _
  invFun := pullConstant r.p G q
  left_inv x := by
    rw [← pull_comp,pullConstant_homotopy hV r.p_i,pull_id]
  right_inv := right_inverse r G q

theorem forget (x : Global (GX (TopCat.of V) G) q) :
    r.sheaf G q hV (globalMap _ q x) = globalMap _ q (r.cech G q hV x) :=
  pullConstant_global r.i x

theorem singular_cech (x : Global (GX (TopCat.of V) G) q) :
    SingularEdge.comparison (TopCat.of Z) G q (r.cech G q hV x) =
      r.singular G q (SingularEdge.comparison (TopCat.of V) G q x) :=
  SingularEdge.natural r.i x

end ANNS.ChapterII.FaceNeighborhood.StrongRetraction
