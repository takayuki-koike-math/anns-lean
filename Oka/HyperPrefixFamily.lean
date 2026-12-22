module

public import Oka.HyperPrefixActive

/-! The pairs of truncation level and total degree up to stabilization form a locally finite family of supports, including for complexes unbounded above. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 106000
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

abbrev PrefixIndex := {p : ℤ × ℤ // p.1 ≤ p.2+1}

def prefixFamily (f : X ⟶ Y) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
    (p : PrefixIndex) := originalGroup f (prefixTo K p.1.1) p.1.2

def indicesFor (x : ℤ × ℕ) :=
  {p : PrefixIndex | x.1 ≤ p.1.1 ∧ x.1 + (x.2 : ℤ) = p.1.2}

theorem finite_indicesFor (x : ℤ × ℕ) : (indicesFor x).Finite := by
  let b := x.1 + (x.2 : ℤ)
  have w := (finite_Icc x.1 (b+1)).image (fun i => (i,b))
  apply Set.Finite.of_injOn (f := fun p : PrefixIndex => p.val) _ Subtype.val_injective.injOn w
  rintro ⟨⟨m,n⟩,h⟩ ⟨u,v⟩
  change b = n at v
  change m ≤ n+1 at h
  exact ⟨m,⟨u,by omega⟩,Prod.ext rfl v⟩

include t in
theorem prefix_locally_finite :
    LocallyFinite (fun p => moduleSupport (prefixFamily f K p)) := by
  intro y
  obtain ⟨V,a,b⟩ := terms_locally_finite t y
  refine ⟨V,a,(b.biUnion (t := indicesFor) fun x _ => finite_indicesFor x).subset ?_⟩
  rintro p ⟨z,c,d⟩
  obtain ⟨i,q,l,e,h⟩ := prefix_witness f K p.1.1 p.1.2 c
  exact mem_iUnion₂.mpr ⟨(i,q),⟨z,h,d⟩,l,e⟩
end Oka.Grauert.AnalyticSpace.Cohomology
