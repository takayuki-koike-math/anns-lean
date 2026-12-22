module

public import ANNSUedaBridge.SurfaceEquivalence
public import ANNSUedaBridge.SurfaceBoundaries
public import ANNSUedaBridge.RadialPanels
public import ANNSUedaBridge.RadialProjection

/-! # ANNS IV.6.14. Equivalence of the two radial cocycle spaces, preserving actual boundaries. -/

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

def compare (e : SurfaceMatch P.total) (n : ℕ) :
    (cycleStages P).E n ≃L[ℂ] (panels P n).cycles :=
  e.cocycleEquiv (complex P) (align P n)

theorem compare_boundary (n : ℕ) (v : (vertexStages P).E n) :
    compare P e n ((rows P).d n v) =
      (panels P n).boundary (e.vertices (complex P) (align P n) v) :=
  e.commute (complex P) (align P n) v

theorem compare_exact (n : ℕ) (v : (cycleStages P).E n) :
    (∃ b,(panels P n).boundary b = compare P e n v) ↔ ∃ b,(rows P).d n b = v := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨y,rfl⟩ := e.vertices_onto (complex P) (align P n) b
    exact ⟨y,(compare P e n).injective ((compare_boundary P e n y).trans hb)⟩
  rintro ⟨b,rfl⟩
  exact ⟨_,(compare_boundary P e n b).symm⟩

theorem compare_at (n : ℕ) (v : (cycleStages P).E n)
    (i j : Fin (panels P n).size) (hx : z ∈ (panels P n).patch i) (hy : z ∈ (panels P n).patch j) :
    (panels P n).atPoint i j z hx hy (compare P e n v).val =
      Scalar.entry P.total (complex P) (U:=lattice P n) v (numbering P i) (numbering P j) z := rfl

end LinearTube
end
end ANNS.ChapterIV.JetTopology
