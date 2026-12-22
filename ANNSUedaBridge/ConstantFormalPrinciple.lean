module

public import ANNSUedaBridge.FormalBaseSection

/-! # ANNS IV.3.4. A simultaneous statement for a nontorsion line bundle -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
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
open Ueda Ueda.Geometry
open ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff
open ComplexGeometry.Atlas
variable (b : B.Pure 1)
namespace LinearModel

local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic AnalyticPicard
open OrderedCech.TopologicalComparison
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [Finite P.I]
  (h : P.IsUnitaryFlat) (l : PlaneCover P)

open scoped ANNS.ChapterIV.SmoothCurve.Logarithmic
open ANNS.ChapterIV.SmoothCurve.Line.InfinitesimalLayer

open JetSystem

variable [ConnectedSpace X] (k : Elliptic.CanonicalZero b)

include k in
/-- IV.3.4, nontorsion case. Pullback is a section regardless of the
asymptotic rate. The maps on all thickenings are identified simultaneously. -/
theorem example_3_4_nontorsion (hn : ¬ IsOfFinAddOrder (line P)) :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    let r := formalMap P b h l
    ∃ (e : (completed (center V)).HOne ≃L[ℂ] BaseOne B)
      (j : ∀ μ,(jets (center V) μ).HOne ≃ₗ[ℂ] BaseOne B)
      (s : (completed (center V)).HOne →L[ℂ] Germ P),
      (∀ x μ,j μ (JetSystem.coefficient (center V) μ x) = e x) ∧
      (∀ y,s y = liftBase P l (e y)) ∧ RightInverse s r ∧
      (∀ x,r x = 0 ↔ x ∈ closure ({0} : Set (Germ P))) ∧
      (0 < alpha P h → ∃ a : Germ P ≃L[ℂ] (completed (center V)).HOne,
        ∀ x,a x = r x) := by
  let _ := charted P b
  let _ := manifold P b
  let _ : T2Space (Total V) := (complex P).hausdorff
  let _ := projectiveUniform (reduced P b) (center_compact P)
  obtain ⟨a,p⟩ := Line.represents h
  let v := (base_basis P l k).some
  exact ⟨constantCompletion P b h l 0 p k v hn,constantJet P b h l 0 p k v hn,
    baseSection P b h l 0 p k v hn,constantCompletion_jet P b h l 0 p k v hn,
    fun _ => rfl,baseSection_right P b h l 0 p k v hn,formalMap_kernel P b h l,
    fun hp => ⟨positiveIso P b h l 0 p k v hn hp,positiveIso_apply P b h l 0 p k v hn hp⟩⟩

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
