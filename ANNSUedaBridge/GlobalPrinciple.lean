module

public import ANNSUedaBridge.GlobalComparison

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Stabilization with both maps identified on sections -/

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

/-- IV.3.7 in degree zero. The inverse is polynomial and projection to
a finite jet is exactly the restriction of an analytic germ. -/
theorem proposition_3_7 :
    let _ := charted P b
    let _ := manifold P b
    let _ := GlobalSections.natural (center V)
    let _ : ∀ n,TopologicalSpace (Thick (center V) n) := jetSpace (center V)
    FiniteDimensional ℂ (Along (center V)) →
      ∀ᶠ N in atTop,
        ∃ E : Along (center V) ≃L[ℂ] Partial P u p N,
        (∀ i (f : Line.Sections P (stageDisc i)) (k : Fin (N+1)),
          E (trace P (compatible P b) i f) k = sectionTerm P u p h i k.val f) ∧
        (∀ x, E.symm x = ∑ i : Fin (N+1),includeTerm P u p h (compatible P b) i.val (x i)) ∧
        (∀ y, (finiteJet P b h u p N).symm (E y) = restrictJet (center V) N y) := by
  let _ := charted P b
  let _ := manifold P b
  let _ := GlobalSections.natural (center V)
  let _ : ∀ n,TopologicalSpace (Thick (center V) n) := jetSpace (center V)
  dsimp only
  intro hf
  filter_upwards [stabilization P u h p (compatible P b) (dilation P b) (fun _ _ => rfl) (LinearModel.split P b)] with N hN
  refine ⟨stable P u h p (compatible P b) (dilation P b) (fun _ _ => rfl) (LinearModel.split P b) hN,?_,?_,?_⟩
  · exact fun i f k => readJet_trace P u h p (compatible P b) (dilation P b) (fun _ _ => rfl) (LinearModel.split P b) N i f k
  · exact stable_inverse P u h p (compatible P b) (dilation P b) (fun _ _ => rfl) (LinearModel.split P b) hN
  · intro y
    exact (parts P u p h (compatible P b) (dilation P b) (fun _ _ => rfl) (LinearModel.split P b) N).apply_symm_apply _

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
