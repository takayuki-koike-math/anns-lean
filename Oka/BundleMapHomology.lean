module

public import Oka.BundleMapDimensions
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! Finite locally free homology and preservation of left homology for pullbacks of constant-rank complexes. -/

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

abbrev descent (C : ShortComplex (SheafOfModules.{0} Y.R)) :=
  cokernel.desc C.f C.g C.zero

def descentIso (C : ShortComplex (SheafOfModules.{0} Y.R)) :
    cokernel C.g ≅ cokernel (descent C) :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel C.g)
    (isCokernelEpiComp (cokernelIsCokernel (descent C)) (cokernel.π C.f)
      (cokernel.π_desc C.f C.g C.zero).symm)

theorem descent_rank (u : ConstantRank (Y := Y) C.f) (v : ConstantRank (Y := Y) C.g) :
    ConstantRank (Y := Y) (descent C) :=
  ⟨u.quotient,v.target,v.quotient.of_iso (descentIso C)⟩

theorem free_homology (u : ConstantRank (Y := Y) C.f) (v : ConstantRank (Y := Y) C.g) :
    FiniteLocallyFree (Y := Y) C.homology :=
  (descent_rank u v).kernel_free.of_iso C.homologyIsoKernelDesc.symm

theorem preserves_left (v : ConstantRank (Y := Y) C.g) (k : Z ⟶ Y) :
    (pull k).PreservesLeftHomologyOf C := by
  have := v.kernel_comparison k
  exact ⟨fun _ => ⟨PreservesKernel.of_iso_comparison (pull k) C.g,inferInstance⟩⟩

def homologyIso (v : ConstantRank (Y := Y) C.g) (k : Z ⟶ Y) :
    (pull k).obj C.homology ≅ (C.map (pull k)).homology :=
  let _ := preserves_left v k
  (C.mapHomologyIso (pull k)).symm
end Oka.Grauert.AnalyticSpace.BundleMap
