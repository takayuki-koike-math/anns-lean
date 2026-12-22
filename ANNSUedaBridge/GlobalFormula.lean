module

public import ANNSUedaBridge.GlobalStableMap

/-! # ANNS IV.3.2 and IV.3.7, degree zero. IV.3.2 in degree zero for a unitary flat line on a compact curve -/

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

/-- IV.3.2 in degree zero for a finite infinitesimal neighborhood. -/
def finiteJet (b : B.Pure 1) (h : P.IsUnitaryFlat)
    (u : P.I → Torus) (p : Represents P a) (N : ℕ) :
    let _ := charted P b
    let _ := manifold P b
    let _ := jetSpace (center V) N
    Thick (center V) N ≃L[ℂ] Partial P u p N := by
  let _ := charted P b
  let _ := manifold P b
  let _ := jetSpace (center V) N
  exact (partsTVS P u p h (compatible P b) (dilation P b) (fun _ _ => rfl) (LinearModel.split P b) N).symm

/-- IV.3.2 in degree zero for the formal neighborhood. -/
def proposition_3_2 (b : B.Pure 1) (h : P.IsUnitaryFlat)
    (u : P.I → Torus) (p : Represents P a) :
    let _ := charted P b
    let _ := manifold P b
    let _ := projective (center V)
    Completion (center V) ≃L[ℂ] (∀ n, ↥(Global P u p n)) := by
  let _ := charted P b
  let _ := manifold P b
  exact productIso P u p h (compatible P b) (dilation P b) (fun _ _ => rfl) (LinearModel.split P b)

theorem completed_germ (i : ℕ) (f : Line.Sections P (stageDisc i)) (n : ℕ) :
    let _ := charted P b
    let _ := manifold P b
    let _ := projective (center V)
    proposition_3_2 P b h u p
        (GlobalSections.series (center V) (trace P (compatible P b) i f)) n =
      sectionTerm P u p h i n f := by
  let _ := charted P b
  let _ := manifold P b
  exact coefficient_trace P u h p (compatible P b) (dilation P b) (fun _ _ => rfl) (LinearModel.split P b) i n f

theorem jet_coordinates (N : ℕ) (i : Fin (N+1)) :
    let _ := charted P b
    let _ := manifold P b
    let _ := jetSpace (center V) N
    let _ := projective (center V)
    ∀ x : Completion (center V),finiteJet P b h u p N (level (center V) N x) i =
      proposition_3_2 P b h u p x i.val :=
  by
  let _ := charted P b
  let _ := manifold P b
  exact fun x => coordinate_eq P u h p (compatible P b) (dilation P b) (fun _ _ => rfl) (LinearModel.split P b) x N i

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
