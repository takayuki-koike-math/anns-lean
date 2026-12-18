module

public import Oka.BundleMapResidue

/-! Specialization to residue vector spaces preserves kernels of constant-rank maps and their homology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.BundleMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 330000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Tensor StalkRing LocalRank RegularSequence CategoryTheory.Limits Cohomology.FibreMap
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {C : ShortComplex (SheafOfModules.{0} Y.R)}
variable {v : P ⟶ Q} {w : A ⟶ B}

theorem ConstantRank.residue_kernel (t : ConstantRank (Y := Y) v) (y : Y) :
    PreservesLimit (parallelPair v 0) (residueFunctor y) := by
  have := t.kernel_comparison (pointIn y)
  let _ := PreservesKernel.of_iso_comparison (pull (pointIn y)) v
  let _ := Functor.preservesFiniteLimits_of_preservesHomology (vectorStalk star)
  exact preservesLimit_of_natIso _ (residueToStalk y).symm

def ConstantRank.residueKernelIso (t : ConstantRank (Y := Y) v) (y : Y) :
    (residueFunctor y).obj (kernel v) ≅ kernel ((residueFunctor y).map v) :=
  let _ := t.residue_kernel y
  PreservesKernel.iso (residueFunctor y) v

theorem residue_left (t : ConstantRank (Y := Y) C.g) (y : Y) :
    (residueFunctor y).PreservesLeftHomologyOf C :=
  ⟨fun _ => ⟨t.residue_kernel y,inferInstance⟩⟩

def residueHomologyIso (t : ConstantRank (Y := Y) C.g) (y : Y) :
    (residueFunctor y).obj C.homology ≅ (C.map (residueFunctor y)).homology :=
  let _ := residue_left t y
  (C.mapHomologyIso (residueFunctor y)).symm
end Oka.Grauert.AnalyticSpace.BundleMap
