module

public import Oka.HyperDegreeResidue
public import Oka.BundleMapResidueDimension

/-! Naturality square between a map of direct image bundles and the original fibre map, whenever both specializations are invertible. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 119000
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
variable (s : IsPullback j g f k) (φ : K ⟶ L)

abbrev baseToPoint (g : W ⟶ Z) (z : Z) := FibreProduct.canonical g (pointIn z)

def fibreIdentify [IsIso (hyperChange (baseToPoint g z) (changed j K) n)] :
    (residueFunctor z).obj (pushGroup j g K n) ≅ fibreGroup f K (k.base z) n :=
  let _ := hyperSpecialize_iso (f := g) (y := z) (K := changed j K) n
  asIso (hyperSpecialize g z (changed j K) n) ≪≫ (fibreTransport s z p l n).symm

variable [IsIso (hyperChange (baseToPoint g z) (changed j K) n)]
variable [IsIso (hyperChange (baseToPoint g z) (changed j L) n)]

theorem fibreIdentify_natural :
    (residueFunctor z).map ((pushFunctor j g n).map φ) ≫
        (fibreIdentify (z := z) (n := n) q c s).hom =
      (fibreIdentify (z := z) (n := n) p l s).hom ≫ (fibreFunctor f (k.base z) n).map φ := by
  change _ ≫ hyperSpecialize g z (changed j L) n ≫ (fibreTransport s z q c n).inv =
    (hyperSpecialize g z (changed j K) n ≫ (fibreTransport s z p l n).inv) ≫ _
  apply (cancel_mono (fibreTransport s z q c n).hom).mp
  rw [assoc,assoc,Iso.inv_hom_id,comp_id,assoc,fibreTransport_natural s z p l q c φ n,assoc,
    Iso.inv_hom_id_assoc]
  exact hyperSpecialize_natural g z ((pull j).mapCochainComplexPlus.map φ) n
end Oka.Grauert.AnalyticSpace.Cohomology
