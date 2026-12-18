module

public import Oka.BundleMapChange

/-! Image comparison compatible with both maps of the canonical factorization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.BundleMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 330000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Tensor StalkRing LocalRank
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {C : ShortComplex (SheafOfModules.{0} Y.R)}
variable {R S : SheafOfModules.{0} Z.R} {v : P ⟶ Q} {w : R ⟶ S}

namespace Change
variable (e : Change k v w) (t : ConstantRank (Y := Y) v)

def images (e : Change k v w) (t : ConstantRank (Y := Y) v) :
    (pull k).obj (Abelian.image v) ≅ Abelian.image w :=
  let _ := t.image_comparison k
  asIso (kernelComparison (cokernel.π v) (pull k)) ≪≫
    kernel.mapIso _ (cokernel.π w) e.right e.cokernels e.π_cokernels

theorem images_ι :
    (e.images t).hom ≫ Abelian.image.ι w = (pull k).map (Abelian.image.ι v) ≫ e.right.hom := by
  let _ := t.image_comparison k
  rw [images,Iso.trans_hom,Category.assoc,Abelian.image.ι,kernel.mapIso_hom,
    kernel.map,kernel.lift_ι,← Category.assoc,asIso_hom,kernelComparison_comp_ι]

theorem factor_images :
    (pull k).map (Abelian.factorThruImage v) ≫ (e.images t).hom =
      e.left.hom ≫ Abelian.factorThruImage w := by
  rw [← cancel_mono (Abelian.image.ι w),Category.assoc,e.images_ι,← Category.assoc,
    ← Functor.map_comp,Abelian.image.fac,Category.assoc,Abelian.image.fac,e.comm]

end Change
end Oka.Grauert.AnalyticSpace.BundleMap
