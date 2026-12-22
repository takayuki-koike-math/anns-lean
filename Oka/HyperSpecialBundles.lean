module

public import Oka.HyperSpecialTransition

/-! Kernels, images and cokernels of the change map are finite locally free on adapted strata, and their formation commutes with all further pullbacks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 136000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
open Hyper.Exchange Tensor ComplexStalk StalkModule Hyper.Terms DerivedCategory
attribute [local instance] StalkModule.structureAt
variable (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable {f K}
variable (t : ProperTerms f K.obj)
open scoped Topology
open RelativeFlatness
variable {y : Y}
variable {d : T ⟶ W} {z : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
variable (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r))
variable {m n : ℤ}
variable (s : IsPullback j g f k)
variable (o : IsPullback a b f (i ≫ k))
variable (h : SpecialDegree f K k n)

namespace SpecialDegree
include p l h

theorem further_rank :
    ConstantRank (Y := D) (hyperChange o K n) :=
  let u := FibreProduct.canonical f k
  (specialTransition u o (UniversalDegree.here h.stable u)).constant (h.constant_rank p l u)

def kernels :
    (pull i).obj (kernel (hyperChange s K n)) ≅ kernel (hyperChange o K n) :=
  (specialTransition s o (UniversalDegree.here h.stable s)).kernels (h.constant_rank p l s)

def images :
    (pull i).obj (Abelian.image (hyperChange s K n)) ≅ Abelian.image (hyperChange o K n) :=
  (specialTransition s o (UniversalDegree.here h.stable s)).images (h.constant_rank p l s)

omit p l in
def cokernels :
    (pull i).obj (cokernel (hyperChange s K n)) ≅ cokernel (hyperChange o K n) :=
  stableCokernels s o (UniversalDegree.here h.stable s)

theorem kernel_inclusion :
    (h.kernels p l s o).hom ≫ kernel.ι (hyperChange o K n) =
      (pull i).map (kernel.ι (hyperChange s K n)) ≫ (pullCompose k i (originalGroup f K n)).inv :=
  (specialTransition s o (UniversalDegree.here h.stable s)).kernels_ι (h.constant_rank p l s)

theorem image_inclusion :
    (h.images p l s o).hom ≫ Abelian.image.ι (hyperChange o K n) =
      (pull i).map (Abelian.image.ι (hyperChange s K n)) ≫ (pushTransition s o n).app K :=
  (specialTransition s o (UniversalDegree.here h.stable s)).images_ι (h.constant_rank p l s)

omit p l in
theorem cokernel_projection :
    (pull i).map (cokernel.π (hyperChange s K n)) ≫ (h.cokernels s o).hom =
      (pushTransition s o n).app K ≫ cokernel.π (hyperChange o K n) :=
  (specialTransition s o (UniversalDegree.here h.stable s)).π_cokernels
end SpecialDegree
end Oka.Grauert.AnalyticSpace.Cohomology
