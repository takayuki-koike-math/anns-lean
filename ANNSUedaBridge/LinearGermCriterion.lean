module

public import ANNSUedaBridge.RadialGermIso
public import ANNSUedaBridge.GermTrichotomy
public import ANNSUedaBridge.DilationPrinciple

/-! # ANNS IV.6.14. The arithmetic and Hausdorff criteria in a compatible complex surface model. -/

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
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

open scoped Manifold ContDiff
variable [Finite P.I]

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic
open ANNS.ChapterIV.SmoothCurve.Line.InfinitesimalLayer
open scoped Panels Functions
variable [ChartedSpace (ℂ × ℂ) (Total V)]
  [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)]
  (e : SurfaceMatch P.total)

variable [CompactSpace X] (hr : ReducedAnalyticCurve (center V))

open OrderedCech.TopologicalComparison
variable [ConnectedSpace X] {b : B.Pure 1} (k : Elliptic.CanonicalZero b) (g : Good P.U)
variable (d : Dilation (center V))

include h l e hr k g

theorem separated_criterion :
    @T2Space (convergent (center V)).HOne (Families.natural (center V)) ↔
      IsOfFinAddOrder (line P) ∨ (¬ IsOfFinAddOrder (line P) ∧ 0 < alpha P h) := by
  let _ := Families.natural (center V)
  let a := (germIso P h l e hr).toHomeomorph
  exact (show T2Space (convergent (center V)).HOne ↔ T2Space (Germ P) from
    ⟨fun _ => a.symm.t2Space,
      fun _ => a.t2Space⟩).trans (example_1_44 P h l k g).1

theorem finite_criterion :
    FiniteDimensional ℂ (convergent (center V)).HOne ↔
      ¬ IsOfFinAddOrder (line P) ∧ 0 < alpha P h := by
  let _ := Families.natural (center V)
  let a := (germIso P h l e hr).toLinearEquiv
  exact (show FiniteDimensional ℂ (convergent (center V)).HOne ↔ FiniteDimensional ℂ (Germ P) from
    ⟨fun _ => a.symm.finiteDimensional,
      fun _ => a.finiteDimensional⟩).trans
      (example_1_44 P h l k g).2.1

include d in
theorem formal_criterion :
    ANNS.ChapterIV.SmoothCurve.Line.FPLB (center V) ↔
      IsOfFinAddOrder (line P) ∨ (¬ IsOfFinAddOrder (line P) ∧ 0 < alpha P h) := by
  let _ : T2Space (Total V) := (complex P).hausdorff
  exact (d.corollary_6_14 hr (center_compact P)).trans (separated_criterion P h l e hr k g)

end LinearTube
end
end ANNS.ChapterIV.JetTopology
