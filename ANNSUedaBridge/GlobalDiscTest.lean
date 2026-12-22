module

public import ANNSUedaBridge.GlobalGermTopology

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Testing continuity on sections over open disc tubes -/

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

abbrev discAround (i : ℕ) : Around (center V) :=
  ⟨domain P (stageDisc i),center_le P i⟩

def asSection (e : SurfaceMatch P.total) (i : ℕ)
    (f : Functions.space (domain P (stageDisc i))) : Line.Sections P (stageDisc i) :=
  Scalar.make P.total (complex P) (domain P (stageDisc i)) (Functions.lift f.val)
    fun y hy => (e _ y).mpr ((Functions.regular f).contMDiffAt
      ((domain P (stageDisc i)).isOpen.mem_nhds hy))

theorem evaluate_asSection (i : ℕ) (f : Functions.space (domain P (stageDisc i)))
    {y : Total V} (hy : y ∈ domain P (stageDisc i)) :
    Scalar.extend P.total (complex P) (asSection P e i f) y = f.val ⟨y,hy⟩ :=
  (Scalar.extend_eq P.total (complex P) (asSection P e i f) ⟨y,hy⟩).trans
    (Functions.lift_val f.val hy)

theorem leg_disc (i : ℕ) (f : Functions.space (domain P (stageDisc i))) :
    leg (center V) (discAround P i) f = trace P e i (asSection P e i f) := by
  apply GlobalSections.ext
  intro y
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [(domain P (stageDisc i)).isOpen.mem_nhds (center_le P i y.property)] with z hz
  exact (Functions.lift_val f.val hz).trans (evaluate_asSection P e i f hz).symm

include h in
theorem disc_test [CompactSpace X] {W : Type*} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [PolynormableSpace ℂ W] (f : Along (center V) →ₗ[ℂ] W) :
    let _ := GlobalSections.natural (center V)
    Continuous f ↔ ∀ i,Continuous (f.comp (leg (center V) (discAround P i))) := by
  let _ := GlobalSections.natural (center V)
  refine (natural_iff (center V) f).trans ⟨fun k i => k _,fun k D => ?_⟩
  obtain ⟨i,r⟩ := cofinal P h D.val D.property
  refine ((k i).comp (Functions.restrictMap r).continuous).congr fun g => ?_
  exact congrArg f (leg_restrict (center V) D (discAround P i) r g)

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
