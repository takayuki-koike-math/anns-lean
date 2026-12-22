module

public import ANNSUedaBridge.GlobalPowerDimension
public import ANNSUedaBridge.GlobalConstants

/-! # ANNS IV.3.2 and IV.3.7, degree zero. All analytic germs on an infinite-order line are constant -/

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
variable [ConnectedSpace X]

include h in
theorem constants_onto (hn : ¬ IsOfFinAddOrder (line P)) :
    let _ := charted P b
    let _ := manifold P b
    Surjective (GlobalSections.constants (center V)) := by
  let _ := charted P b
  let _ := manifold P b
  dsimp only
  intro x
  obtain ⟨i,f,rfl⟩ := represent P h (compatible P b) x
  obtain ⟨c,hc⟩ := Line.constant h (radial i) hn f
  refine ⟨c,GlobalSections.ext fun y => ?_⟩
  apply Subtype.ext
  rw [constant_at]
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [(domain P (stageDisc i)).isOpen.mem_nhds (center_le P i y.property)] with z hz
  exact (hc ⟨z,hz⟩).symm.trans (Scalar.extend_eq P.total (complex P) f ⟨z,hz⟩).symm

def constantsIso (b : B.Pure 1) (h : P.IsUnitaryFlat) (hn : ¬ IsOfFinAddOrder (line P)) :
    let _ := charted P b
    let _ := manifold P b
    let _ := GlobalSections.natural (center V)
    ℂ ≃L[ℂ] Along (center V) := by
  let _ := charted P b
  let _ := manifold P b
  let _ := GlobalSections.natural (center V)
  let _ : IsTopologicalAddGroup (Along (center V)) := GlobalSections.group (center V)
  let _ : PolynormableSpace ℂ (Along (center V)) := GlobalSections.convex (center V)
  let _ : T2Space (Along (center V)) := (proposition_3_3 P b h).1
  let x : X := Classical.arbitrary X
  have c : (center V).Nonempty := ⟨⟨x,0⟩,rfl⟩
  exact (LinearEquiv.ofBijective _ ⟨constants_injective _ c,constants_onto P b h hn⟩).toContinuousLinearEquiv

theorem constantsIso_apply (hn : ¬ IsOfFinAddOrder (line P)) (c : ℂ) :
    let _ := charted P b
    let _ := manifold P b
    let _ := GlobalSections.natural (center V)
    constantsIso P b h hn c = GlobalSections.constants (center V) c := by
  let _ := charted P b
  let _ := manifold P b
  rfl

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
