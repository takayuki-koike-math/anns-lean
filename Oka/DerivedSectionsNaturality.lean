module

public import Oka.DerivedSectionsKernel

/-! The comparison from syzygies to derived evaluation is onto and natural for any pair of resolutions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DerivedSections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Resolution HomologicalComplex InjectiveResolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} (U : Opens X)
variable (a : M ⟶ N) (I : InjectiveResolution M) (J : InjectiveResolution N) (q : ℕ)

attribute [local instance] additive

abbrev scMap : sc U I q ⟶ sc U J q :=
  (shortComplexFunctor' _ (ComplexShape.up ℕ) (q-1) q (q+1)).map
    (((ev R U).mapHomologicalComplex _).map (desc a J I))

theorem iso_natural :
    (derived R U q).map a ≫ (iso U J q).hom =
      (iso U I q).hom ≫ ShortComplex.homologyMap (scMap U a I J q) := by
  unfold iso derived
  rw [Iso.trans_hom,Iso.trans_hom,← Category.assoc,Horseshoe.desc_natural,
    Category.assoc,Canonical.homology_natural,Category.assoc]

theorem π_natural :
    π U I q ≫ ShortComplex.homologyMap (scMap U a I J q) =
      (ev R U).map (Canonical.syzMap a I J q) ≫ π U J q := by
  apply Canonical.lift_natural
  change (ev R U).map (inc I q) ≫ (ev R U).map ((desc a J I).f q) =
    (ev R U).map (Canonical.syzMap a I J q) ≫ (ev R U).map (inc J q)
  rw [← Functor.map_comp,← Functor.map_comp,Canonical.syzMap_inc]

def classOf : Sec (syz I q) U →ₗ[Coeff R U] (derived R U q).obj M :=
  (π U I q ≫ (iso U I q).inv).hom

theorem class_hom (x : Sec (syz I q) U) :
    (iso U I q).hom (classOf U I q x) = π U I q x := by
  change (iso U I q).hom ((π U I q ≫ (iso U I q).inv) x) = _
  rw [← ConcreteCategory.comp_apply,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem class_onto : Function.Surjective (classOf U I q) := by
  intro x
  obtain ⟨z,hz⟩ := onto U I q ((iso U I q).hom x)
  refine ⟨z,(ModuleCat.mono_iff_injective (iso U I q).hom).mp inferInstance ?_⟩
  rw [class_hom,hz]

theorem class_zero (x : Sec (syz I q) U) :
    classOf U I q x = 0 ↔ Cech.Boundary I q x := by
  rw [← ((ModuleCat.mono_iff_injective (iso U I q).hom).mp inferInstance).eq_iff,
    map_zero,class_hom,kernel]

theorem class_natural (x : Sec (syz I q) U) :
    (derived R U q).map a (classOf U I q x) =
      classOf U J q (action (Canonical.syzMap a I J q) U x) := by
  apply (ModuleCat.mono_iff_injective (iso U J q).hom).mp inferInstance
  rw [← ConcreteCategory.comp_apply,iso_natural,ConcreteCategory.comp_apply,class_hom,class_hom]
  exact ConcreteCategory.congr_hom (π_natural U a I J q) x
end Oka.Grauert.DerivedSections
