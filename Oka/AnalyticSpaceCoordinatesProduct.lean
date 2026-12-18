module

public import Oka.AnalyticSpaceCoordinatesChart
public import Oka.AnalyticSpaceProductTheory

/-! Every pair of analytic spaces admits products locally on both factors. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm AnalyticEvaluation SteinFactor Cartan


namespace Coordinates
variable {W X Y Z : AnalyticSpace}

theorem affine_product (I J : Type) [Fintype I] [Fintype J] :
    AdmitsProduct (space I) (space J) :=
  ⟨_,_,_,ReducedProduct.product (euclidean_atlas I) (euclidean_atlas J)⟩

theorem Embeddable.product (a : Embeddable X) (b : Embeddable Z) :
    AdmitsProduct X Z := by
  obtain ⟨I,fI,U,i,h⟩ := a
  obtain ⟨J,fJ,V,j,k⟩ := b
  exact ((((affine_product I J).opened (OpenPart.immersion V)).closed k).flip.opened
    (OpenPart.immersion U) |>.closed h).flip

theorem local_products (x : X) (z : Z) :
    ∃ (U : Opens X) (V : Opens Z), x ∈ U ∧ z ∈ V ∧
      AdmitsProduct (OpenPart.space U) (OpenPart.space V) := by
  obtain ⟨U,h,a⟩ := locally_embeddable x
  obtain ⟨V,k,b⟩ := locally_embeddable z
  exact ⟨U,V,h,k,a.product b⟩
end Coordinates
end Oka.Grauert.AnalyticSpace
