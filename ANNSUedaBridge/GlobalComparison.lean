module

public import ANNSUedaBridge.GlobalFormula

/-! # ANNS IV.3.2 and IV.3.7, degree zero. The formal comparison in degree zero and the closure of the origin -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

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
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open scoped Manifold ContDiff DirectSum ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
open ComplexGeometry.Atlas
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

namespace FunctionsZero
open GlobalSections
open LinearModel (charted manifold compatible dilation)
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  (b : B.Pure 1) (h : P.IsUnitaryFlat)
  (u : P.I → Torus) {a : Edges P.U Torus} (p : Represents P a)

include h in
theorem proposition_3_3 :
    let _ := charted P b
    let _ := manifold P b
    let _ := GlobalSections.natural (center V)
    let _ := projective (center V)
    T2Space (Along (center V)) ∧
      Continuous (GlobalSections.series (center V)) ∧
      Injective (GlobalSections.series (center V)) ∧
      ∀ x : Along (center V),GlobalSections.series (center V) x = 0 ↔
        x ∈ closure ({0} : Set (Along (center V))) := by
  let _ := charted P b
  let _ := manifold P b
  let _ := GlobalSections.natural (center V)
  let _ := projective (center V)
  obtain ⟨a,p⟩ := represents h
  exact ⟨separated P 0 h p (compatible P b) (dilation P b) (fun _ _ => rfl) (LinearModel.split P b),
    series_continuous P 0 h p (compatible P b) (dilation P b) (fun _ _ => rfl) (LinearModel.split P b),
    faithful P 0 h p (compatible P b) (dilation P b) (fun _ _ => rfl) (LinearModel.split P b),
    kernel P 0 h p (compatible P b) (dilation P b) (fun _ _ => rfl) (LinearModel.split P b)⟩

omit [CompactSpace X] in
theorem proposition_3_7_injective :
    let _ := charted P b
    let _ := manifold P b
    Injective (polynomial P u p h (compatible P b)) := by
  let _ := charted P b
  let _ := manifold P b
  exact polynomial_injective P u h p (compatible P b) (dilation P b) (fun _ _ => rfl)

theorem completed_polynomial (x : ⨁ k, Global P u p k) (n : ℕ) :
    let _ := charted P b
    let _ := manifold P b
    let _ := projective (center V)
    proposition_3_2 P b h u p
        (GlobalSections.series (center V) (polynomial P u p h (compatible P b) x)) n = x n := by
  let _ := charted P b
  let _ := manifold P b
  exact readJet_polynomial P u h p (compatible P b) (dilation P b) (fun _ _ => rfl) (LinearModel.split P b) n x (Fin.last n)

include h in
theorem proposition_3_7_criterion :
    let _ := charted P b
    let _ := manifold P b
    FiniteDimensional ℂ (Along (center V)) ↔
      ∀ᶠ n in atTop, Subsingleton (Global P u p n) := by
  let _ := charted P b
  let _ := manifold P b
  exact criterion P u h p (compatible P b) (dilation P b) (fun _ _ => rfl) (LinearModel.split P b)

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
