module

public import Oka.SyzygyPushforward
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Evaluate a module resolution on any open set and identify the cycles. -/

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

abbrev ev (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) (U : Opens X) :=
  SheafOfModules.evaluation.{0} R (op U)

theorem additive : (ev R U).Additive := by
  unfold ev SheafOfModules.evaluation
  infer_instance

attribute [local instance] additive

abbrev derived (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) (U : Opens X) (q : ℕ) :=
  (ev R U).rightDerived q

abbrev K := ((ev R U).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
abbrev sc := (K U I).sc' (q-1) q (q+1)
abbrev H := (sc U I q).homology

def iso : (derived R U q).obj M ≅ H U I q :=
  I.isoRightDerivedObj (ev R U) q ≪≫
    (K U I).homologyIsoSc' _ _ _ (by cases q <;> simp) (by simp)

abbrev arrow : (ev R U).obj (syz I q) ⟶ (sc U I q).X₂ := (ev R U).map (inc I q)

theorem arrow_zero : arrow U I q ≫ (sc U I q).g = 0 := by
  change (ev R U).map (inc I q) ≫ (ev R U).map (Resolution.d I q) = 0
  rw [← Functor.map_comp,inc_d,Functor.map_zero]

def π : (ev R U).obj (syz I q) ⟶ H U I q :=
  (sc U I q).liftCycles _ (arrow_zero U I q) ≫ (sc U I q).homologyπ

theorem onto : Function.Surjective (π U I q) := by
  intro x
  let C := sc U I q
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective C.homologyπ).mp inferInstance x
  have e : C.g (C.iCycles y) = 0 :=
    ConcreteCategory.congr_hom C.iCycles_g y
  obtain ⟨z,hz⟩ := Cech.inc_of_cycle I q (U := U) (C.iCycles y) e
  refine ⟨z,congrArg C.homologyπ ?_⟩
  apply (ModuleCat.mono_iff_injective C.iCycles).mp inferInstance
  exact (ConcreteCategory.congr_hom (C.liftCycles_i _ (arrow_zero U I q)) z).trans hz
end Oka.Grauert.DerivedSections
