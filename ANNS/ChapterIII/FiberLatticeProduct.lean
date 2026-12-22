module

public import ANNS.ChapterIII.FiberDiscClassification

/-! # ANNS III.2.209. The complete statement and the disc alternatives for an arbitrary elliptic curve presented as ℂ/L. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3480000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle

open ANNS OrderedCech.TopologicalComparison
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models oneScalars
open Kazama
variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
variable {V : ↥(TopCat.of (Elliptic.Curve L)) → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation (X := ↥(TopCat.of (Elliptic.Curve L))) (Elliptic.model L) V 1) [Finite P.I]
variable (h : P.IsUnitaryFlat) (l : PlaneCover (X := TopCat.of (Elliptic.Curve L)) P)
variable {m : ℕ} (hm : 0 < m) (ord : addOrderOf (line (X := TopCat.of (Elliptic.Curve L)) P) = m)
variable (g : Good P.U) {R : ℝ} (hr : 0 < R) (j : Bool)

include h ord g in
theorem lattice_product :
    ∃ u : P.I → Torus, ∃ t : Trivializes (X := TopCat.of (Elliptic.Curve L)) P u m,
      ProductFormula (X := TopCat.of (Elliptic.Curve L)) P u hm l t := by
  let := Elliptic.connected L
  let := Elliptic.compact L
  exact product_of_good (X := TopCat.of (Elliptic.Curve L)) P h l hm ord (Elliptic.curveCanonical L) g

include l g hr in
theorem lattice_disc :
    let _ : CompactSpace ↥(TopCat.of (Elliptic.Curve L)) := Elliptic.compact L
    let _ : ConnectedSpace ↥(TopCat.of (Elliptic.Curve L)) := Elliptic.connected L
    let _ := oneScalars (X := TopCat.of (Elliptic.Curve L)) P (disc j R)
    let _ := oneTopology (X := TopCat.of (Elliptic.Curve L)) P (disc j R)
    (T2Space (HOne (X := TopCat.of (Elliptic.Curve L)) P (disc j R)) ↔
      IsOfFinAddOrder (line (X := TopCat.of (Elliptic.Curve L)) P) ∨
        alpha (X := TopCat.of (Elliptic.Curve L)) P h = 1) ∧
    (FiniteDimensional ℂ (HOne (X := TopCat.of (Elliptic.Curve L)) P (disc j R)) ↔
      ¬ IsOfFinAddOrder (line (X := TopCat.of (Elliptic.Curve L)) P) ∧ alpha (X := TopCat.of (Elliptic.Curve L)) P h = 1) ∧
    (FiniteDimensional ℂ (HOne (X := TopCat.of (Elliptic.Curve L)) P (disc j R)) →
      Module.finrank ℂ (HOne (X := TopCat.of (Elliptic.Curve L)) P (disc j R)) = 1) := by
  let := Elliptic.connected L
  let := Elliptic.compact L
  let _ := oneScalars (X := TopCat.of (Elliptic.Curve L)) P (disc j R)
  exact disc_classification (X := TopCat.of (Elliptic.Curve L)) P h l (Elliptic.curveCanonical L) g j hr

end ANNS.ChapterIII.FiberExpansion.Line
