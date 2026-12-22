module

public import Oka.HyperMapTransition

/-! Right derived global sections of the ordinary fibre and the criterion for isomorphisms on its true analytic groups. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 108000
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
variable (s : IsPullback j g f k) {φ : K ⟶ L}
variable (o : IsPullback a b f (i ≫ k)) (u : ∀ n, AdaptedDegree f φ k n)

abbrev derivedFibre (f : X ⟶ Y) (y : Y) :=
  (pull (pullback.fst f (pointIn y))).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⋙
    (ev (fibreSpace f y).R ⊤).rightDerivedFunctorPlus

theorem derivedFibre_iso (y : Y) :
    IsIso ((derivedFibre f y).map φ) ↔ ∀ n, IsIso ((fibreFunctor f y n).map φ) := by
  rw [DerivedCategory.Plus.isIso_iff]
  apply forall_congr'
  intro n
  let a := (DerivedCategory.Plus.homologyFunctor _ n).map ((derivedFibre f y).map φ)
  let A := ModuleCat.restrictScalars.{0} (fibreSpace f y).scalars
  change IsIso a ↔ IsIso (A.map a)
  exact ⟨fun _ => inferInstance,fun _ => isIso_of_reflects_iso a A⟩

theorem derivedFibre_zero (y : Y) :
    IsZero ((derivedFibre f y).obj K) ↔ ∀ n, IsZero (fibreGroup f K y n) := by
  rw [Hyper.zero_iff]
  apply forall_congr'
  intro n
  rw [ModuleCat.isZero_iff_subsingleton,ModuleCat.isZero_iff_subsingleton]
  rfl

variable [PreconnectedSpace Z] [Nonempty D] (w : Z)

include u o p l q c in
theorem derived_map_one_fibre :
    IsIso ((derivedAfter a b).map φ) ↔ IsIso ((derivedFibre f (k.base w)).map φ) :=
  derivedAfter_map φ |>.trans ((forall_congr' fun n =>
    AdaptedDegree.one_iso p l q c (u n) o w).trans (derivedFibre_iso _).symm)
end Oka.Grauert.AnalyticSpace.Cohomology
