module

public import ANNSUedaBridge.GlobalDiscTest

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Scalar coefficients from the Cauchy integral vary continuously -/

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

variable (d : Dilation (center V)) (hd : ∀ t y,d.act t y = LinearModel.scale t y)

open scoped DirectSum ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
variable (sp : d.Split)

open scoped Functions

omit [ChartedSpace (ℂ × ℂ) (Total V)] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)] in
def testLoop (h : P.IsUnitaryFlat) (m : ℕ) (hi : x ∈ P.U i) :
    C(↥(Loop (baseRadius (stageDisc m))),↥(domain P (stageDisc m))) :=
  (p.fiber h (radial m) u hi).comp
    ⟨fun z => ⟨z.val,(radial m).circle (radial m).base z.property⟩,
      continuous_subtypeVal.subtype_mk _⟩

theorem value_continuous (m n : ℕ) (hi : x ∈ P.U i) :
    Continuous fun f : Functions.space (domain P (stageDisc m)) =>
      value P u p (sectionTerm P u p h m n (asSection P e m f)) i x := by
  let R := baseRadius (stageDisc m)
  have hR : 0 < R := (radial m).base.1
  let g := (ContinuousMap.compCLM ℂ ℂ (testLoop P u p h m hi)).comp
    (Functions.space (domain P (stageDisc m))).subtypeL
  let v := Laurent.monomial hR (-(n:ℤ)-1)
  refine ((integrate hR).continuous.comp
    ((continuous_const (y:=v)).mul g.continuous)).congr fun f => ?_
  rw [sectionTerm,term_apply P u (radial m) p n _ hi]
  refine integrate_eq hR (v * g f) (localFamily P u (asSection P e m f) i x) (n:=n) ?_
  intro w hw
  exact congrArg (w^(-(n:ℤ)-1) * ·)
    (evaluate_asSection P e m f (testLoop P u p h m hi ⟨w,hw⟩).property).symm

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
