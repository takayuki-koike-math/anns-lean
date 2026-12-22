module

public import ANNSUedaBridge.GlobalFiniteCriterion

/-! # ANNS IV.3.2 and IV.3.7, degree zero. When the high powers vanish the inverse is a finite polynomial -/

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

theorem assemble_continuous (N : ℕ) :
    let _ := GlobalSections.natural (center V)
    Continuous (assemble P u p h e N) := by
  let _ := GlobalSections.natural (center V)
  let _ : IsTopologicalAddGroup (Along (center V)) := GlobalSections.group (center V)
  let _ : PolynormableSpace ℂ (Along (center V)) := GlobalSections.convex (center V)
  let _ := part_finite P u p N
  let _ := partial_separated P u p N
  exact (assemble P u p h e N).continuous_of_finiteDimensional

def stable {N : ℕ} (f : Bijective (readJet P u p h e d hd sp N)) :
    let _ := GlobalSections.natural (center V)
    Along (center V) ≃L[ℂ] Partial P u p N := by
  let _ := GlobalSections.natural (center V)
  exact { toLinearMap := readJet P u p h e d hd sp N
          invFun := assemble P u p h e N
          left_inv := fun y => f.1 (readJet_assemble P u h p e d hd sp N _)
          right_inv := readJet_assemble P u h p e d hd sp N
          continuous_toFun := readJet_continuous P u h p e d hd sp N
          continuous_invFun := assemble_continuous P u h p e N }

theorem stable_inverse {N : ℕ} (f : Bijective (readJet P u p h e d hd sp N))
    (x : Partial P u p N) :
    let _ := GlobalSections.natural (center V)
    (stable P u h p e d hd sp f).symm x =
      ∑ i : Fin (N+1), includeTerm P u p h e i.val (x i) := by
  let _ := GlobalSections.natural (center V)
  exact WeightSystem.block_apply (includeTerm P u p h e) N x

end FunctionsZero
end LinearTube
end
end ANNS.ChapterIV.JetTopology
