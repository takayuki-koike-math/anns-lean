module

public import Oka.HyperDerivedFibre

/-! Constructibility of the isomorphism locus of a derived fibre map and a finite test of the universal comparison on a connected stratum. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 120000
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
variable (r : ProperTerms f L.obj)

def failures (f : X ⟶ Y) (φ : K ⟶ L) (y : Y) :=
  {n | ¬ IsIso ((fibreFunctor f y n).map φ)}

theorem failures_subset (f : X ⟶ Y) (φ : K ⟶ L) (y : Y) :
    failures f φ y ⊆ fibreDegrees f K y ∪ fibreDegrees f L y := by
  intro n h
  by_contra w
  have a : IsZero (fibreGroup f K y n) := Classical.byContradiction fun t => w (.inl t)
  have b : IsZero (fibreGroup f L y n) := Classical.byContradiction fun t => w (.inr t)
  exact h (a.isIso b _)

include t r

theorem failures_stratified (φ : K ⟶ L) :
    Stratified Y (failures f φ) := by
  have h : failures f φ = fun y => {n | ¬ (fibreSize f K y n = fibreSize f L y n ∧
      hyperCorank f φ y n = 0)} := by
    funext y
    exact Set.ext fun n => not_congr (hyper_iso_corank t.proper t.coherent r.proper r.coherent φ y n)
  rw [h]
  exact (fibre_stratified t).combine
    ((fibre_stratified r).pair (hyper_corank_stratified t.proper t.coherent φ r)) (fun a b => {n | ¬ (a n = b.1 n ∧ b.2 n = 0)})

theorem failures_on_compact (φ : K ⟶ L) {B : Set Y} (v : IsCompact B) :
    (⋃ y ∈ B, failures f φ y).Finite := by
  apply ((fibreDegrees_compact t v).union (fibreDegrees_compact r v)).subset
  intro n e
  obtain ⟨y,b,h⟩ := mem_iUnion₂.mp e
  exact (failures_subset f φ y h).imp (fun i => mem_iUnion₂.mpr ⟨y,b,i⟩)
    (fun i => mem_iUnion₂.mpr ⟨y,b,i⟩)

theorem derived_iso_locus (φ : K ⟶ L) :
    OnCompacts Y {y | IsIso ((derivedFibre f y).map φ)} := by
  have e : {y | IsIso ((derivedFibre f y).map φ)} = {y | failures f φ y = ∅} := by
    ext y
    simp only [Set.mem_ofPred_eq,failures,Set.eq_empty_iff_forall_notMem,not_not]
    exact derivedFibre_iso _
  rw [e]
  exact (failures_stratified t r φ).test (· = ∅)

include u o in
theorem derived_finite_test [PreconnectedSpace Z] [Nonempty D] (w : Z) :
    IsIso ((derivedAfter a b).map φ) ↔
      ∀ n ∈ fibreDegrees f K (k.base w) ∪ fibreDegrees f L (k.base w),
        IsIso ((fibreFunctor f (k.base w) n).map φ) := by
  rw [derived_map_one_fibre t.proper t.coherent r.proper r.coherent o u w,derivedFibre_iso]
  exact ⟨fun h n _ => h n,fun h n => by
    by_contra e
    exact e (h n (failures_subset f φ _ e))⟩
end Oka.Grauert.AnalyticSpace.Cohomology
