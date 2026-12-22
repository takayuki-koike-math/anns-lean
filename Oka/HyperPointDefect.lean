module

public import Oka.HyperCorankDegree
public import Oka.HyperReselectionTests
public import Oka.ResidueRankPoint

/-! The actual vector space cokernel agrees with the residue of the sheaf cokernel at the terminal analytic point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 113000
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
variable (s : IsPullback j g f k) (w : IsPullback d b g i)

def pointCokernelIso {P Q : SheafOfModules.{0} pt.R} (v : P ⟶ Q)
    {A B : ModuleCat.{0} ℂ} (u : A ⟶ B)
    (a : A ≅ (vectorStalk star).obj P) (b : B ≅ (vectorStalk star).obj Q)
    (h : u = a.hom ≫ (vectorStalk star).map v ≫ b.inv) :
    cokernel u ≅ (residueFunctor star).obj (cokernel v) := by
  let _ := Functor.preservesFiniteColimits_of_preservesHomology (vectorStalk star)
  have e : u ≫ b.hom = a.hom ≫ (vectorStalk star).map v := by
    rw [h,assoc,assoc,b.inv_hom_id,comp_id]
  exact cokernel.mapIso _ _ a b e ≪≫ (PreservesCokernel.iso (vectorStalk star) v).symm ≪≫
    (pointResidue (cokernel v) star).toModuleIso.symm

def specialDefect (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (y : Y) (n : ℤ) :=
  Module.finrank ℂ ↥(cokernel (hyperSpecialize f y K n))

def specialCokernelIso (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (y : Y) (n : ℤ) :
    cokernel (hyperSpecialize f y K n) ≅
      (residueFunctor star).obj (cokernel (hyperChange (FibreProduct.canonical f (pointIn y)) K n)) :=
  pointCokernelIso _ _ ((residueToStalk y).app (originalGroup f K n))
    (pointGroup (pullback.snd f (pointIn y)) (fibreComplex f K y) n) rfl

theorem specialDefect_eq (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (y : Y) (n : ℤ) :
    specialDefect f K y n = corank (hyperChange (FibreProduct.canonical f (pointIn y)) K n) star :=
  (specialCokernelIso f K y n).toLinearEquiv.finrank_eq
end Oka.Grauert.AnalyticSpace.Cohomology
