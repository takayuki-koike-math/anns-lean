module

public import ANNSUedaBridge.RadialPull
public import ANNSUedaBridge.RadialStein
public import ANNSUedaBridge.PrimitiveAfterShrink

/-! # ANNS IV.6.14. Vanishing in H¹ of germs is exactly eventual exactness on the original radial cover. -/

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
include h hr

theorem zero_criterion (n : ℕ) (v : (cycleStages P).E n) :
    toGerm P e n v = 0 ↔ ∃ m,∃ w : n ≤ m,∃ b,(rows P).d m b = (cycleStages P).move n m w v := by
  let _ : T2Space (Total V) := (complex P).hausdorff
  constructor
  · let A := classicalDefiningCover (center V) hr
      (Manuscript.surfaceCartanCore_from_anns (Total V)).cartier
    intro hz
    obtain ⟨s,hs⟩ := ((panels P n).exact_iff A (center_compact P) (compare P e n v)).mp hz
    have hw : center V ⊆ (iSup s.window : Opens (Total V)) :=
      fun x hx => Opens.mem_iSup.mpr (s.property.2 x hx)
    obtain ⟨m,w,t⟩ := cofinal_above P h _ hw n
    refine ⟨m,w,(compare_exact P e m _).mp ?_⟩
    rw [compare_move]
    exact s.zero_refinement hs (refinement P w) ((whole P m).le.trans t)
  rintro ⟨m,w,b,hb⟩
  rw [← toGerm_move P e n m w v,← hb]
  change (panels P m).toGerm (compare P e m _) = 0
  rw [compare_boundary]
  exact (panels P m).boundary_zero _

end LinearTube
end
end ANNS.ChapterIV.JetTopology
