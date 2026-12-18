module

public import Oka.BundleMapDimensions

/-! Transport of constant rank, kernel and cokernel along a cartesian comparison of arrows. -/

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

structure Change {Y Z : AnalyticSpace} (k : Z ⟶ Y)
    {P Q : SheafOfModules.{0} Y.R} (v : P ⟶ Q)
    {R S : SheafOfModules.{0} Z.R} (w : R ⟶ S) where
  left : (pull k).obj P ≅ R
  right : (pull k).obj Q ≅ S
  comm : (pull k).map v ≫ right.hom = left.hom ≫ w

namespace Change
variable (e : Change k v w) (t : ConstantRank (Y := Y) v)

include e t in
theorem constant : ConstantRank (Y := Z) w :=
  (t.pullback k).transport e.left e.right e.comm

def kernels (e : Change k v w) (t : ConstantRank (Y := Y) v) :
    (pull k).obj (kernel v) ≅ kernel w :=
  t.kernelIso k ≪≫ kernel.mapIso _ _ e.left e.right e.comm

def cokernels (e : Change k v w) :
    (pull k).obj (cokernel v) ≅ cokernel w :=
  PreservesCokernel.iso (pull k) v ≪≫ cokernel.mapIso _ _ e.left e.right e.comm

theorem kernels_ι :
    (e.kernels t).hom ≫ kernel.ι w = (pull k).map (kernel.ι v) ≫ e.left.hom := by
  rw [kernels,Iso.trans_hom,Category.assoc,kernel.mapIso_hom,kernel.map,kernel.lift_ι,
    ← Category.assoc,t.kernelIso_ι]

theorem π_cokernels :
    (pull k).map (cokernel.π v) ≫ e.cokernels.hom = e.right.hom ≫ cokernel.π w := by
  simp [cokernels,cokernel.map,← Category.assoc]

end Change
end Oka.Grauert.AnalyticSpace.BundleMap
