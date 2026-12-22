module

public import Oka.HyperBiprodFlat
public import Oka.HyperArrowSupport

/-! An additive stalk functor with scalars restricted from the local ring of the source to that of the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 124000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a₀ : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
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
open RegularSequence Hyper.Numeric
variable (a₁ : ∀ i, FlatAlong f.lift (K.obj.X i) y X.scalars)
variable (a₂ : ∀ i, FlatAlong f.lift (L.obj.X i) y X.scalars)
variable (t' : ProperTerms f L.obj)
variable {M N : SheafOfModules.{0} X.R} (x : X)

def relativeStalk (f : X ⟶ Y) (x : X) (M : SheafOfModules.{0} X.R) :
    ModuleCat.{0} (Y.LocalRing (f.base x)) :=
  let _ := Module.compHom (G X.scalars M x) (f.stalkMap x)
  ModuleCat.of _ (G X.scalars M x)

def relativeAction (f : X ⟶ Y) (x : X) (u : M ⟶ N) :
    relativeStalk f x M ⟶ relativeStalk f x N :=
  let _ := Module.compHom (G X.scalars M x) (f.stalkMap x)
  let _ := Module.compHom (G X.scalars N x) (f.stalkMap x)
  ModuleCat.ofHom {
    toFun := morph X.scalars x u
    map_add' := map_add _
    map_smul' := fun r z => StalkModule.act_natural X.scalars x u (f.stalkMap x r) z }

def relativeFibreStalk (f : X ⟶ Y) (x : X) :
    SheafOfModules.{0} X.R ⥤ ModuleCat.{0} (Y.LocalRing (f.base x)) where
  obj M := relativeStalk f x M
  map u := relativeAction f x u
  map_id _ := ModuleCat.hom_ext (LinearMap.ext (fun z => ComplexStalk.id X.scalars z))
  map_comp u v := ModuleCat.hom_ext (LinearMap.ext (fun z => ComplexStalk.comp X.scalars u v z))

instance (f : X ⟶ Y) (x : X) : (relativeFibreStalk f x).Additive where
  map_add {_ _ u v} :=
    ModuleCat.hom_ext (LinearMap.ext (fun z => Perfect.morph_plus X.scalars x u v z))

theorem flatOver_sum (p : FlatOver f.lift M X.scalars x)
    (q : FlatOver f.lift N X.scalars x) : FlatOver f.lift (M ⊞ N) X.scalars x :=
  flat_biprod (relativeFibreStalk f x) (M := M) (N := N) p q
end Oka.Grauert.AnalyticSpace.Cohomology
