module

public import ANNS.ChapterIII.EffectiveTwistProduct
public import ANNS.ChapterIII.CurveHighDegree

/-! # ANNS III.2.177. The ideal of x + y and its degree, also on the diagonal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.NonnegativeCohomology
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

attribute [local instance] carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]
open Cartier Cartier.Twist Principal KodairaEmbedding
variable (L : HolBundle.Object A 1)

abbrev atTwo (x y : X) : DefiningIdeal A.object :=
  ideal (product_effective (effective_point A.manifold (A.pure_iff.mpr b) x)
    (effective_point A.manifold (A.pure_iff.mpr b) y))

omit [CompactSpace X] [ConnectedSpace X] in
theorem atTwo_stalk (x y z : X) :
    (atTwo b x y).atPoint z = A.idealStalk {x} z * A.idealStalk {y} z := by
  rw [atTwo,product_ideal (effective_point A.manifold (A.pure_iff.mpr b) x) (effective_point A.manifold (A.pure_iff.mpr b) y),ideal_point,ideal_point,atlas_vanishing,atlas_vanishing]
  rfl

theorem point_value (x : X) :
    algebraicDegree b (pic (pointDivisor A.manifold (A.pure_iff.mpr b) x)) = 1 := by
  have hx := value_one b (point A.manifold (A.pure_iff.mpr b) x)
  rw [← point_order] at hx
  change algebraicDegree b (pic (ofWeil A.manifold _)) = 1 at hx
  rw [ofWeil_toWeil] at hx
  exact hx

theorem double_value (x y : X) :
    algebraicDegree b (lineClass (atTwo b x y).asModule (ideal_rank _)) = -2 := by
  unfold atTwo
  rw [(class_eq_iff (ideal_rank _) (rank _)).mpr ⟨idealIso _⟩]
  change algebraicDegree b (pic (_ * _)⁻¹) = -2
  rw [pic_inv,pic_mul,map_neg,map_add,point_value,point_value]
  norm_num

theorem double_zero (x y : X)
    (h : 2 * (genus A : ℤ) < algebraicDegree b (Line.cl L)) :
    H1Zero ((atTwo b x y).tensorWith L.sheaf) := by
  have hJ : Modules.Invertible (atTwo b x y).asModule := ideal_rank _
  have hL : Modules.Invertible (show Mod A.object from L.sheaf) := L.rank
  apply high_degree b (Framing.invertible_tensor hJ hL)
  erw [Framing.remark_3_104_tensor hJ hL,map_add,double_value]
  change _ < -2 + algebraicDegree b (Line.cl L)
  omega

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex
