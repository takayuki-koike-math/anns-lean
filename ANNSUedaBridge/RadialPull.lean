module

public import ANNSUedaBridge.RadialEquivalence

/-! # ANNS IV.6.14. The comparison intertwines the two ways of restricting a cocycle. -/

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

theorem compare_move {n m : ℕ} (w : n ≤ m) (v : (cycleStages P).E n) :
    compare P e m ((cycleStages P).move n m w v) =
      (refinement P w).pull (compare P e n v) := by
  apply (panels P m).ext_cycles
  intro i j z hi hj
  let p := numbering P i
  let q := numbering P j
  let r := subpatch P (nested w)
  have hp : z ∈ lattice P m p := hi
  have hq : z ∈ lattice P m q := hj
  rw [compare_at]
  change Scalar.entry P.total (complex P) (U:=lattice P m) _ p q z =
    Scalar.entry P.total (complex P) (U:=lattice P n) v p q z
  rw [Scalar.entry_eq P.total (complex P) _ hp hq,
    Scalar.entry_eq P.total (complex P) v (decreasing P w p hp) (decreasing P w q hq)]
  exact Scalar.pull_values P.total (complex P) r v.val p q ⟨z,hp,hq⟩

def toGerm (e : SurfaceMatch P.total) (n : ℕ) :
    (cycleStages P).E n →ₗ[ℂ] (convergent (center V)).HOne :=
  (panels P n).toGerm.comp (compare P e n).toLinearMap

theorem toGerm_move (n m : ℕ) (w : n ≤ m) (v : (cycleStages P).E n) :
    toGerm P e m ((cycleStages P).move n m w v) = toGerm P e n v := by
  change (panels P m).toGerm (compare P e m _) = _
  rw [compare_move]
  exact (refinement P w).pull_class _

end LinearTube
end
end ANNS.ChapterIV.JetTopology
