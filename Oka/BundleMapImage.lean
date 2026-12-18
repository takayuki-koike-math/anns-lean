module

public import Oka.BundleMapKernel

/-! Compatibility of pullback with the image submodule and both maps in the canonical factorization. -/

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

theorem ConstantRank.image_comparison (t : ConstantRank (Y := Y) v) (k : Z ⟶ Y) :
    IsIso (kernelComparison (cokernel.π v) (pull k)) := by
  have s := t.after_short k
  have b : Epi (kernelComparison (cokernel.π v) (pull k)) :=
    (ShortComplex.exact_iff_epi_kernel_lift _).mp s.exact
  have a : Mono ((pull k).map (kernel.ι (cokernel.π v))) := s.mono_f
  have m : Mono (kernelComparison (cokernel.π v) (pull k)) :=
    mono_of_mono_fac (kernelComparison_comp_ι _ _)
  exact isIso_of_mono_of_epi _

def ConstantRank.imageIso (t : ConstantRank (Y := Y) v) (k : Z ⟶ Y) :
    (pull k).obj (Abelian.image v) ≅ Abelian.image ((pull k).map v) :=
  let _ := t.image_comparison k
  asIso (kernelComparison (cokernel.π v) (pull k)) ≪≫
    kernel.mapIso _ (cokernel.π ((pull k).map v)) (Iso.refl _) (PreservesCokernel.iso (pull k) v)
      (by rw [PreservesCokernel.π_iso_hom,Iso.refl_hom,Category.id_comp])

theorem ConstantRank.imageIso_ι (t : ConstantRank (Y := Y) v) (k : Z ⟶ Y) :
    (t.imageIso k).hom ≫ Abelian.image.ι ((pull k).map v) = (pull k).map (Abelian.image.ι v) := by
  let _ := t.image_comparison k
  rw [imageIso,Iso.trans_hom,Category.assoc]
  simp only [kernel.mapIso_hom,Abelian.image.ι,Iso.refl_hom]
  simp

theorem ConstantRank.factor_imageIso (t : ConstantRank (Y := Y) v) (k : Z ⟶ Y) :
    (pull k).map (Abelian.factorThruImage v) ≫ (t.imageIso k).hom =
      Abelian.factorThruImage ((pull k).map v) := by
  rw [← cancel_mono (Abelian.image.ι ((pull k).map v)),Category.assoc,t.imageIso_ι,
    ← Functor.map_comp,Abelian.image.fac,Abelian.image.fac]
end Oka.Grauert.AnalyticSpace.BundleMap
