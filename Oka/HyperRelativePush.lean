module

public import Oka.HyperRelativeProper
public import Oka.HyperSupportedPush

/-! A relative form of derived Grauert between categories with support proper over an arbitrary auxiliary base. -/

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
variable [T2Space X]
variable [T2Space Y] {Z : Type} [TopologicalSpace Z] (g : TopCat.of Y ⟶ TopCat.of Z)

include a b m

theorem relative_closed (K : DerivedCategory.Plus (SheafOfModules.{0} R))
    (t : a.supported (properFamily (f ≫ g)) K) :
    b.supported (properFamily g) ((direct σ).rightDerivedFunctorPlus.obj K) := by
  let _ := b.analytic.locallyCompact
  have p : IsProperMap (fun x : totalSupport K => g (f x.val)) := t.2.2
  have r : (properFamily f).onLocal R K := ⟨t.2.1,proper_first p⟩
  have w := a.supported_closed b m K ⟨t.1,r⟩
  have i := image_support (σ := σ) K (each_proper r)
  exact ⟨w.1,w.2,closed_restrict (proper_second p) (total_closed _ w.2) i⟩

abbrev relativePush : a.DProper (f ≫ g) ⥤ b.DProper g :=
  restrictFunctor (a.supported (properFamily (f ≫ g))) (b.supported (properFamily g))
    (direct σ).rightDerivedFunctorPlus (a.relative_closed b m g)

theorem relativePush_tri : (a.relativePush b m g).IsTriangulated :=
  inferInstance

def relativePushIso :
    a.relativePush b m g ⋙ (b.supported (properFamily g)).ι ≅
      (a.supported (properFamily (f ≫ g))).ι ⋙ (direct σ).rightDerivedFunctorPlus :=
  restrictionIso _ _ _ (a.relative_closed b m g)
end Oka.Grauert.Ringed.IsComplexSpace
