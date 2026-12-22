module

public import ANNSUedaBridge.RadialTopologyTest
public import ANNSUedaBridge.RadialLF

/-! # ANNS IV.6.14. A linear homeomorphism with actual cohomology of the sheaf of germs. -/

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

def germPresentation (h : P.IsUnitaryFlat) (l : PlaneCover P) (e : SurfaceMatch P.total)
    (hr : ReducedAnalyticCurve (center V)) :
    let _ := Families.natural (center V)
    (rows P).Realization (convergent (center V)).HOne := by
  let _ := Families.natural (center V)
  exact {
    q := toGerm P e
    compat := toGerm_move P e
    onto := germ_onto P h l e
    exact_iff := zero_criterion P h e hr
    continuous := toGerm_continuous P e
    final := final_criterion P h l e hr }

/-- The comparison for the actual derived H¹ of the disk bundles and of the sheaf of
holomorphic germs along the zero section, with their locally convex topologies. -/
def germIso (h : P.IsUnitaryFlat) (l : PlaneCover P) (e : SurfaceMatch P.total)
    (hr : ReducedAnalyticCurve (center V)) :
    let _ := Families.natural (center V)
    Germ P ≃L[ℂ] (convergent (center V)).HOne := by
  let _ := Families.natural (center V)
  let _ := Families.convex (id : Panels (center V) → Panels (center V))
  exact (presentation P h l).iso.symm.trans (germPresentation P h l e hr).iso

theorem germIso_apply (n : ℕ) (v : (cycleStages P).E n) :
    let _ := Families.natural (center V)
    germIso P h l e hr (germ P n (projectAt P n v)) =
      (panels P n).toGerm (compare P e n v) := by
  let _ := Families.natural (center V)
  let _ := Families.convex (id : Panels (center V) → Panels (center V))
  let x := (rows P).boundaries.mkQ ((cycleStages P).leg n v)
  have q : (presentation P h l).iso x = germ P n (projectAt P n v) :=
    (presentation P h l).iso_apply n v
  rw [← q]
  change (germPresentation P h l e hr).iso
    ((presentation P h l).iso.symm ((presentation P h l).iso x)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (germPresentation P h l e hr).iso_apply n v

end LinearTube
end
end ANNS.ChapterIV.JetTopology
