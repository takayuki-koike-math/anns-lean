module

public import Oka.BundleMapRank

/-! The canonical kernel comparison and its compatibility with the inclusion. -/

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
variable {v : P ⟶ Q} {w : A ⟶ B}

variable (t : ConstantRank (Y := Y) v)

theorem ConstantRank.before_short (t : ConstantRank (Y := Y) v) (k : Z ⟶ Y) :
    ((before v).map (pull k)).ShortExact :=
  pull_short k (short_before v) (fun _ => t.image.flat _)

theorem ConstantRank.after_short (t : ConstantRank (Y := Y) v) (k : Z ⟶ Y) :
    ((after v).map (pull k)).ShortExact :=
  pull_short k (short_after v) (fun _ => t.quotient.flat _)

include t

theorem ConstantRank.kernel_comparison (k : Z ⟶ Y) : IsIso (kernelComparison v (pull k)) :=
  comparison_of_rows v _ (t.before_short k) (t.after_short k).mono_f

def ConstantRank.kernelIso (t : ConstantRank (Y := Y) v) (k : Z ⟶ Y) :
    (pull k).obj (kernel v) ≅ kernel ((pull k).map v) :=
  let _ := t.kernel_comparison k
  asIso (kernelComparison v (pull k))

theorem ConstantRank.kernelIso_ι (k : Z ⟶ Y) :
    (t.kernelIso k).hom ≫ kernel.ι ((pull k).map v) = (pull k).map (kernel.ι v) :=
  kernelComparison_comp_ι _ _
end Oka.Grauert.AnalyticSpace.BundleMap
