module

public import Oka.HyperComplexStable
public import Oka.AnalyticSpacePureReflect

/-! Transport of the good locus along isomorphisms of complexes and the canonical comparison of two successive pullbacks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 112000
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

include t in
theorem complex_good_iso (u : K ≅ L)
    (l : ProperTerms f L.obj) (e : y ∉ complexException f K) :
    y ∉ complexException f L := by
  rw [outside_complex l]
  constructor
  · intro i
    let v := ((CochainComplex.Plus.ι _) ⋙ HomologicalComplex.eval _ (.up ℤ) i).mapIso u
    exact Generic.of_iso v (coefficient_good e i)
  · intro p
    obtain ⟨r,w⟩ := prefix_free_near t e p.1.1 p.1.2
    let v := (directCoh f.lift.σ p.1.2).mapIso
      (windowIso u ((-p.1.1 : ℤ) : EInt) ⊤)
    exact ⟨r,Generic.free_of_iso v y w⟩

def changedCompose (j : W ⟶ X) (d : T ⟶ W)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) :
    changed (d ≫ j) K ≅ changed d (changed j K) :=
  (CochainComplex.Plus.ι _).preimageIso
    (HomologicalComplex.Hom.isoOfComponents
      (C₁ := (changed (d ≫ j) K).obj) (C₂ := (changed d (changed j K)).obj)
      (fun i => pullCompose j d (K.obj.X i))
      (fun i l _ => (pullCompose_natural (f := j) d (K.obj.d i l)).symm))
end Oka.Grauert.AnalyticSpace.Cohomology
