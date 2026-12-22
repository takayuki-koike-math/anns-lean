module

public import ANNS.ChapterIII.PicardRealLinear
public import ANNS.ChapterIII.DolbeaultScalarComparison
public import ANNS.ChapterIII.TrivialLineSheaf
public import ANNS.ChapterIII.HodgeNumbers

/-! # ANNS III.2.138. Identifying H¹(X,O) with the (0,1) Dolbeault space of scalar forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
attribute [local instance] OrderedCech.has_ext realModule
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open LocalCoordinates Coherence ANNS.ChapterII.SheafModules
open QuotientCoherence (germAt germAt_res)
open Potentials.FlatLines (loc hol inclusion sheafI sheafI_map sheaf_injective)
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open Bidegree Bidegree.WithFrame
open HolBundle.Presentation.Dolbeault
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {n : ℕ} {A : Atlas Y}
attribute [local instance] complexOnO realOnO towerOnO

open CartanSerre (scalarModule linearComparison)
open Oka.Grauert.Serre (complexModule)
attribute [local instance] ANNS.ChapterII.sections_additive

def trivialLine (A : Atlas Y) :
    let _ := scalarModule (ProductBundle.bundle A 1).sheaf A.object.scalar 1
    (Underlying.D _ 1).obj (ProductBundle.bundle A 1).sheaf ≃ₗ[ℂ]
      Hs (O A.object) 1 := by
  let N := SheafOfModules.unit (structureSheaf A.object)
  let _ := scalarModule (ProductBundle.bundle A 1).sheaf A.object.scalar 1
  let _ := scalarModule N A.object.scalar 1
  let e := ((Underlying.D _ 1).mapIso (ProductBundle.lineIso A)).toLinearEquiv
  let d : (Underlying.D _ 1).obj (ProductBundle.bundle A 1).sheaf ≃ₗ[ℂ]
      (Underlying.D _ 1).obj N :=
    { e.toAddEquiv with map_smul' := fun r x => e.map_smul (A.object.scalar r) x }
  exact d.trans (linearComparison N A.object.scalar 1)

def dol [SigmaCompactSpace Y] (b : A.Pure n) :
    Dol (ProductBundle.bundle A 1) 0 1 ≃ₗ[ℂ] Hs (O A.object) 1 :=
  let _ := scalarModule (ProductBundle.bundle A 1).sheaf A.object.scalar 1
  (Dolbeault.sheafComparison b (ProductBundle.bundle A 1).functionEncoding 1).trans (trivialLine A)

variable [CompactSpace Y] {b : A.Pure n}

include b in
theorem complex_dimension : Module.finrank ℂ (Hs (O A.object) 1) = DeRham.number A 0 1 :=
  (dol b).finrank_eq.symm

theorem finite_O (g : Fundamental.Metric b) : FiniteDimensional ℂ (Hs (O A.object) 1) := by
  let _ := DeRham.finite_piece g (IsUnitaryFlat.trivial A 1).metric 0 1
  exact FiniteDimensional.of_surjective _ (dol b).surjective

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
