module

public import ANNSUedaBridge.RadialPanels
public import ANNSUedaBridge.SteinIndependence

/-! # ANNS IV.6.14. Cofinal Stein panels over a compact base with plane patches. -/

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
open AnalyticGerm
open scoped Panels Functions
variable [ChartedSpace (ℂ × ℂ) (Total V)]
  [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)]
  (e : SurfaceMatch P.total)

include h e l

theorem stein_panels (n : ℕ) (i : Fin (panels P n).size) :
    Panels.Stein ((panels P n).patch i) := by
  let _ : T2Space (Total V) := (complex P).hausdorff
  obtain ⟨a,p⟩ := represents h
  apply e.stein
  exact patch_stein P 0 h (radial n) p (stein_base P l (numbering P i))

variable [CompactSpace X]

theorem stein_cofinal : Families.SteinCofinal (panels P) := by
  intro W hw
  obtain ⟨n,hn⟩ := cofinal P h W hw
  exact ⟨n,fun i => ⟨((panels P n).patch_le i).trans
    ((whole P n).le.trans hn),stein_panels P h l e n i⟩⟩

theorem generates : Families.Generates (panels P) := by
  let _ : T2Space (Total V) := (complex P).hausdorff
  exact Families.generates_of_stein _ (center_compact P) (stein_cofinal P h l e)

theorem natural_topology (hr : ReducedAnalyticCurve (center V)) :
    Families.topology (panels P) = Families.natural (center V) := by
  let _ : T2Space (Total V) := (complex P).hausdorff
  exact Families.topology_stein _ hr (center_compact P) (stein_cofinal P h l e)

end LinearTube
end
end ANNS.ChapterIV.JetTopology
