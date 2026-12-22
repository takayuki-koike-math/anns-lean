module

public import Oka.HyperDiscMorse
public import Oka.GenericCohomologyTransport

/-! Only the terms from the lower bound through the chosen cutoff need satisfy coherence, proper support and flatness hypotheses. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 115000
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
variable (s : IsPullback j g f k)
open RegularSequence
variable (a : ∀ i, FlatAlong f.lift (K.obj.X i) y X.scalars)
open CurveSelection
variable (b' : ∀ z i, FlatAlong f.lift (K.obj.X i) z X.scalars)
open Hyper.Numeric
variable {r u : ℤ} [K.obj.IsStrictlyGE r]

def IntervalTerms (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (r u : ℤ) :=
  ∀ i ∈ Set.Icc r u, ProperSupport f.base (K.obj.X i) ∧ Coherent X.R (K.obj.X i)

def IntervalFlat (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (r u : ℤ) (y : Y) := ∀ i ∈ Set.Icc r u, FlatAlong f.lift (K.obj.X i) y X.scalars

theorem prefix_ge (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (r u : ℤ) [K.obj.IsStrictlyGE r] : (prefixTo K u).obj.IsStrictlyGE r := by
  apply (CochainComplex.isStrictlyGE_iff _ _).mpr
  intro i h
  by_cases v : Hyper.Terms.active ((-u : ℤ) : EInt) ⊤ i
  · exact (K.obj.isZero_of_isStrictlyGE r i h).of_iso (termIso K.obj v)
  exact off_zero K.obj v

theorem prefix_outside {i : ℤ} (h : i ∉ Set.Icc r u) : IsZero ((prefixTo K u).obj.X i) := by
  by_cases t : i < r
  · exact CochainComplex.isStrictlyGE_iff _ _ |>.mp (prefix_ge K r u) i t
  apply off_zero
  intro v
  have e : -u ≤ -i := by simpa using v.1
  exact h ⟨not_lt.mp t,neg_le_neg_iff.mp e⟩

def prefixTermIso {i : ℤ} (e : i ≤ u) :
    (prefixTo K u).obj.X i ≅ K.obj.X i :=
  Hyper.Terms.termIso K.obj (a := ((-u : ℤ) : EInt)) (b := ⊤) (i := i)
    ⟨by simpa using e,(Hyper.Terms.full_active i).2⟩

theorem IntervalTerms.proper (t : IntervalTerms f K r u) : ProperTerms f (prefixTo K u).obj := by
  apply ProperTerms.interval _ _ r u (fun i v => prefix_outside v)
  · intro i
    by_cases v : i ∈ Set.Icc r u
    · exact Godement.proper_subset (t i v).1 (window_smaller K _ _ i)
    have e := Leray.zero_support.mp (prefix_outside (K := K) v)
    have : CompactSpace (moduleSupport ((prefixTo K u).obj.X i)) :=
      isCompact_iff_compactSpace.mp (e.symm ▸ isCompact_empty)
    exact (f.base.hom.continuous.comp continuous_subtypeVal).isProperMap
  · intro i
    by_cases v : i ∈ Set.Icc r u
    · exact (IsComplexSpace.of_space X).stable_coherent.of_iso (prefixTermIso v.2) (t i v).2
    exact (IsComplexSpace.of_space X).stable_coherent.zero (prefix_outside v)

theorem IntervalFlat.prefix (v : IntervalFlat f K r u y) :
    ∀ i, FlatAlong f.lift ((prefixTo K u).obj.X i) y X.scalars := by
  intro i x hx
  by_cases e : i ∈ Set.Icc r u
  · exact (Generic.flat_of_iso (prefixTermIso e.2) x).mpr (v i e x hx)
  exact flat_off f ((off_test X.R x).zero (prefix_outside e))
end Oka.Grauert.AnalyticSpace.Cohomology
