module

public import Oka.HyperFibreTransport
public import Oka.HyperFibreRanks

/-! Arbitrary analytic change of the ambient base preserves the actual groups of every ordinary fibre, including maps on them. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 112000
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
variable (s : IsPullback j g f k) (z : Z)
variable (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r))

section
variable {A B : Type*} [Category* A] [Category* B] {F G : A ⥤ B} {k h : A}
variable {e : F ⟶ G}

def InvertibleAt.isoApp (a : InvertibleAt k e) : F.obj k ≅ G.obj k :=
  let _ := a.app
  asIso (e.app k)

theorem InvertibleAt.natural (a : InvertibleAt k e) (b : InvertibleAt h e) (u : k ⟶ h) :
    F.map u ≫ b.isoApp.hom = a.isoApp.hom ≫ G.map u :=
  e.naturality u

end

def fibreTransport (n : ℤ) :
    fibreGroup f K (k.base z) n ≅ fibreGroup g (changed j K) z n :=
  (iterated_at s z p l n).isoApp

include p l in
theorem fibreTransport_natural (q : ∀ r, ProperSupport f.base (L.obj.X r))
    (m : ∀ r, Coherent X.R (L.obj.X r)) (u : K ⟶ L) (n : ℤ) :
    (fibreFunctor f (k.base z) n).map u ≫ (fibreTransport s z q m n).hom =
      (fibreTransport s z p l n).hom ≫
        (fibreFunctor g z n).map ((pull j).mapCochainComplexPlus.map u) :=
  (iterated_at s z p l n).natural (iterated_at s z q m n) u

include s p l in
theorem fibre_size_pull (n : ℤ) :
    fibreSize g (changed j K) z n = fibreSize f K (k.base z) n :=
  (fibreTransport s z p l n).symm.toLinearEquiv.finrank_eq
end Oka.Grauert.AnalyticSpace.Cohomology
