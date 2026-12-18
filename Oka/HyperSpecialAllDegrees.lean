module

public import Oka.HyperSpecialStrata

/-! Finite test in all degrees for commutation with a nonempty test base, uniform over each compact subset of the original base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 104000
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
variable (s : IsPullback j g f k)
variable (o : IsPullback a b f (i ≫ k))
variable (v : ∀ n, SpecialDegree f K k n)

def comparisonRange (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (B : Set Y) : Set ℤ :=
  ((fun p : ℤ × ℕ => p.1 + p.2) '' {p | (termRegions f K p ∩ B).Nonempty}) ∪
    ⋃ y ∈ B, profileDegrees (Row.profile f K.obj y)

include t in
theorem comparisonRange_finite {B : Set Y} (c : IsCompact B) :
    (comparisonRange f K B).Finite :=
  (((terms_locally_finite t).finite_nonempty_inter_compact c).image _).union
    (degree_compact t c)

include t in
theorem specialFailures_subset {B : Set Y} (e : y ∈ B) :
    specialFailures f K y ⊆ comparisonRange f K B := by
  intro n h
  rcases special_failure_support t.proper t.coherent y n h with a | a
  · obtain ⟨i,q,r,l⟩ := term_witness f K n a
    exact .inl ⟨(i,q),⟨y,l,e⟩,r⟩
  · exact .inr (mem_iUnion₂.mpr ⟨y,e,fibreDegrees_subset t y a⟩)

include v o

include p l in
theorem comparison_failures [Nonempty D] (z : Z) :
    {n | ¬ IsIso (hyperChange o K n)} = specialFailures f K (k.base z) :=
  Set.ext fun n => not_congr ((v n).one_iso p l o z)

include t

theorem special_finite_test [Nonempty D] (z : Z) {B : Set Y} (c : IsCompact B)
    (e : k.base z ∈ B) :
    (comparisonRange f K B).Finite ∧
      ((∀ n, IsIso (hyperChange o K n)) ↔
        ∀ n ∈ comparisonRange f K B, IsIso (hyperSpecialize f (k.base z) K n)) := by
  refine ⟨comparisonRange_finite t c,fun h n _ =>
    ((v n).one_iso t.proper t.coherent o z).mp (h n),?_⟩
  intro h n
  apply ((v n).one_iso t.proper t.coherent o z).mpr
  by_contra w
  exact w (h n (specialFailures_subset t e w))

theorem comparison_bad_degrees_finite [Nonempty D] (z : Z) :
    {n | ¬ IsIso (hyperChange o K n)}.Finite := by
  rw [comparison_failures t.proper t.coherent o v z]
  exact (special_failures_compact t (isCompact_singleton (x := k.base z))).subset
    (fun _ h => mem_iUnion₂.mpr ⟨_,mem_singleton _,h⟩)
end Oka.Grauert.AnalyticSpace.Cohomology
