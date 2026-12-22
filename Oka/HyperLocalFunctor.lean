module

public import Oka.HyperLocalPush

/-! The triangulated restriction to locally bounded coherent cohomology, without a global relative dimension bound. -/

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
variable [T2Space X] (p : IsProperMap f)

def coherentLocal : ObjectProperty (DerivedCategory.Plus (SheafOfModules.{0} R)) :=
  a.stable_coherent.plus ⊓ locallyBounded R

instance coherentLocal_tri : a.coherentLocal.IsTriangulated := by
  unfold coherentLocal
  infer_instance

instance coherentLocal_iso : a.coherentLocal.IsClosedUnderIsomorphisms := by
  unfold coherentLocal
  infer_instance

abbrev DLocal := a.coherentLocal.FullSubcategory

include a b m p in
theorem local_closed (K : DerivedCategory.Plus (SheafOfModules.{0} R))
    (t : a.coherentLocal K) : b.coherentLocal ((direct σ).rightDerivedFunctorPlus.obj K) :=
  ⟨a.plus_closed b m p K t.1,a.local_push b m K p t.1 t.2⟩

abbrev localDerivedPush : a.DLocal ⥤ b.DLocal :=
  restrictFunctor a.coherentLocal b.coherentLocal (direct σ).rightDerivedFunctorPlus (a.local_closed b m p)

theorem localDerivedPush_tri : (a.localDerivedPush b m p).IsTriangulated :=
  inferInstance

def localDerivedPushIso :
    a.localDerivedPush b m p ⋙ b.coherentLocal.ι ≅
      a.coherentLocal.ι ⋙ (direct σ).rightDerivedFunctorPlus :=
  restrictionIso _ _ _ (a.local_closed b m p)
end Oka.Grauert.Ringed.IsComplexSpace
