module

public import Oka.HyperSections
public import Oka.HyperExactSpectral
public import Oka.FibreCohomologyFunctor

/-! Global section cohomology with scalars restricted to the complex numbers, compared naturally with ordinary sheaf cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 153000
open CategoryTheory.Category AnalyticSpace BaseChange
attribute [local instance] Projection.pull_additive DerivedSections.additive Horseshoe.derived_additive
attribute [local instance] HasDerivedCategory.standard
variable {X Y : AnalyticSpace} (X : AnalyticSpace)
variable {M N : SheafOfModules.{0} X.R}

abbrev complexSections (q : ℕ) : SheafOfModules.{0} X.R ⥤ ModuleCat.{0} ℂ :=
  derived X.R ⊤ q ⋙ ModuleCat.restrictScalars X.scalars

def sectionIso (M : SheafOfModules.{0} X.R) (q : ℕ) :
    (complexSections X q).obj M ≅ H X M q :=
  let _ := Serre.complexModule X.scalars M q
  (Hyper.ordinary X.scalars M q).toModuleIso

def classicalMap (u : M ⟶ N) (q : ℕ) : H X M q ⟶ H X N q :=
  ModuleCat.ofHom (X := ↥(H X M q)) (Y := ↥(H X N q)) (Serre.linearMap X.scalars q u)

@[reassoc]
theorem sectionIso_natural (u : M ⟶ N) (q : ℕ) :
    (complexSections X q).map u ≫ (sectionIso X N q).hom =
      (sectionIso X M q).hom ≫ classicalMap X u q := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact DerivedSections.natural u (injectiveResolution M) (injectiveResolution N) q x

def classical (q : ℕ) : SheafOfModules.{0} X.R ⥤ ModuleCat.{0} ℂ where
  obj M := H X M q
  map u := classicalMap X u q
  map_id M := by
    rw [← cancel_epi (sectionIso X M q).hom,← sectionIso_natural,
      (complexSections X q).map_id,comp_id,id_comp]
  map_comp u v := by
    rw [← cancel_epi (sectionIso X _ q).hom,← sectionIso_natural,
      (complexSections X q).map_comp,assoc,sectionIso_natural,← assoc,sectionIso_natural,assoc]

def classicalIso (q : ℕ) : complexSections X q ≅ classical X q :=
  NatIso.ofComponents (fun M => sectionIso X M q) (fun u => sectionIso_natural X u q)
end Oka.Grauert.AnalyticSpace.Cohomology
