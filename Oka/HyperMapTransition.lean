module

public import Oka.HyperPushTransition

/-! Formation of kernels, images and cokernels on a stratum commutes with every analytic base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 111000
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
variable (q : ∀ r, ProperSupport f.base (L.obj.X r)) (c : ∀ r, Coherent X.R (L.obj.X r))
variable (s : IsPullback j g f k) {φ : K ⟶ L}
variable (h : AdaptedDegree f φ k n) (o : IsPullback a b f (i ≫ k))

def AdaptedDegree.transition :
    Change i ((pushFunctor j g n).map φ) ((pushFunctor a b n).map φ) :=
  transitionSquare s o (UniversalDegree.here h.source s) (UniversalDegree.here h.target s) φ

include p l q c s h o in
theorem AdaptedDegree.universal_constant :
    ConstantRank (Y := D) ((pushFunctor a b n).map φ) :=
  (h.transition s o).constant (h.constant_rank p l q c s)

def AdaptedDegree.kernelIso :
    (pull i).obj (kernel ((pushFunctor j g n).map φ)) ≅ kernel ((pushFunctor a b n).map φ) :=
  (h.transition s o).kernels (h.constant_rank p l q c s)

def AdaptedDegree.imageIso :
    (pull i).obj (Abelian.image ((pushFunctor j g n).map φ)) ≅
      Abelian.image ((pushFunctor a b n).map φ) :=
  (h.transition s o).images (h.constant_rank p l q c s)

def AdaptedDegree.cokernelIso :
    (pull i).obj (cokernel ((pushFunctor j g n).map φ)) ≅ cokernel ((pushFunctor a b n).map φ) :=
  (h.transition s o).cokernels

include p l q c s h o in
theorem AdaptedDegree.universal_bundles :
    FiniteLocallyFree (Y := D) (kernel ((pushFunctor a b n).map φ)) ∧
    FiniteLocallyFree (Y := D) (Abelian.image ((pushFunctor a b n).map φ)) ∧
    FiniteLocallyFree (Y := D) (cokernel ((pushFunctor a b n).map φ)) :=
  let e := h.universal_constant p l q c s o
  ⟨e.kernel_free,e.image,e.quotient⟩
end Oka.Grauert.AnalyticSpace.Cohomology
