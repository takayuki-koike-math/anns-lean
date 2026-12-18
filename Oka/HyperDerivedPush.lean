module

public import Oka.HyperGrauert
public import Oka.HyperRestriction

/-! Grauert as a triangulated functor on the full subcategory of complexes with coherent cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 158000
universe w w'
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]

abbrev DPlus := a.stable_coherent.Above
abbrev DBounded := a.stable_coherent.Both

variable [T2Space X] (p : IsProperMap f)
include a b m p in
theorem plus_closed (L : DerivedCategory.Plus (SheafOfModules.{0} R))
    (t : a.stable_coherent.plus L) :
    b.stable_coherent.plus ((direct σ).rightDerivedFunctorPlus.obj L) :=
  a.hyper_grauert b m L p t

abbrev derivedPush : a.DPlus ⥤ b.DPlus :=
  restrictFunctor a.stable_coherent.plus b.stable_coherent.plus
    (direct σ).rightDerivedFunctorPlus (a.plus_closed b m p)

theorem derivedPush_tri : (a.derivedPush b m p).IsTriangulated :=
  inferInstance

def derivedPushIso :
    a.derivedPush b m p ⋙ b.stable_coherent.plus.ι ≅
      a.stable_coherent.plus.ι ⋙ (direct σ).rightDerivedFunctorPlus :=
  restrictionIso _ _ _ (a.plus_closed b m p)

theorem plus_degree (L : a.DPlus) (i : ℤ) :
    Coherent S (coh ((a.derivedPush b m p).obj L).obj i) :=
  ((a.derivedPush b m p).obj L).property i
end Oka.Grauert.Ringed.IsComplexSpace
