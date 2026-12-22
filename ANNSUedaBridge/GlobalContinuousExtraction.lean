module

public import ANNSUedaBridge.GlobalCircleTest
public import ANNSUedaBridge.GlobalPointEvaluations

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Continuity of the entire coefficient map in degree zero -/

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

variable [CompactSpace X]

open scoped Functions

def coefficient (h : P.IsUnitaryFlat) (e : SurfaceMatch P.total) (d : Dilation (center V))
    (hd : ∀ t y,d.act t y = LinearModel.scale t y) (sp : d.Split) (n : ℕ) : Along (center V) →ₗ[ℂ] Global P u p n :=
  (LinearMap.proj n).comp ((components P u p h e d hd sp).comp (GlobalSections.series (center V)))

theorem coefficient_trace (i n : ℕ) (f : Line.Sections P (stageDisc i)) :
    coefficient P u p h e d hd sp n (trace P e i f) = sectionTerm P u p h i n f :=
  readJet_trace P u h p e d hd sp n i f (Fin.last n)

theorem coefficient_continuous (n : ℕ) :
    let _ := GlobalSections.natural (center V)
    Continuous (coefficient P u p h e d hd sp n) := by
  let _ := GlobalSections.natural (center V)
  let c := coefficient P u p h e d hd sp n
  apply (eval_embedding P u p n).isInducing.continuous_iff.mpr
  apply continuous_pi
  intro t
  let w : Along (center V) →ₗ[ℂ] ℂ :=
    (LinearMap.proj t).comp ((evalMap P u p n).comp c)
  apply (disc_test P h w).mpr
  intro m
  refine (value_continuous P u h p e m n t.2.property).congr fun f => ?_
  change _ = value P u p (coefficient P u p h e d hd sp n
    (leg (center V) (discAround P m) f)) t.1 t.2.val
  rw [leg_disc P e,coefficient_trace]

theorem all_continuous :
    let _ := GlobalSections.natural (center V)
    Continuous ((components P u p h e d hd sp).comp (GlobalSections.series (center V))) := by
  let _ := GlobalSections.natural (center V)
  exact continuous_pi fun n => coefficient_continuous P u h p e d hd sp n

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
