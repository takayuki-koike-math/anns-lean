module

public import ANNSUedaBridge.GlobalMonomialEmbedding
public import ANNSUedaBridge.GlobalWeights
public import ANNSUedaBridge.GlobalCompletion
public import ANNSUedaBridge.DiscCofinality
public import ANNSUedaBridge.CompactZeroSection

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Realizing every global germ on a single disc tube -/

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



namespace FunctionsZero
open TwistSections
variable {n : ℕ}
local notation "S₀" => Line.baseSpace (B := B)

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic GlobalSections
open scoped Manifold ContDiff
variable [ChartedSpace (ℂ × ℂ) (Total V)]
  [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)] (e : SurfaceMatch P.total)

def trace (i : ℕ) (f : Line.Sections P (stageDisc i)) : Along (center V) :=
  GlobalSections.ofOpen (D:=domain P (stageDisc i)) (center_le P i)
    (Scalar.extend P.total (complex P) f) fun y hy =>
      ((e _ y).mp (Scalar.good P.total (complex P) f hy)).contMDiffWithinAt

include h in
theorem represent [CompactSpace X] (x : Along (center V)) :
    ∃ i, ∃ f : Line.Sections P (stageDisc i), trace P e i f = x := by
  let _ : T2Space (Total V) := (complex P).hausdorff
  obtain ⟨D,g,w,hw,rfl⟩ := GlobalSections.realize (center_compact P) x
  obtain ⟨i,r⟩ := cofinal P h D g
  let f := Scalar.make P.total (complex P) (domain P (stageDisc i)) w
    fun y hy => (e _ _).mpr (hw.contMDiffAt (D.isOpen.mem_nhds (r hy)))
  refine ⟨i,f,GlobalSections.ext fun y => ?_⟩
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [(domain P (stageDisc i)).isOpen.mem_nhds (center_le P i y.property)] with z hz
  exact Scalar.extend_eq P.total (complex P) f ⟨z,hz⟩

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
