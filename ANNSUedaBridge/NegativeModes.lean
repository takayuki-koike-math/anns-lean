module

public import ANNSUedaBridge.FormalTrichotomy

/-! # ANNS IV.3.5–9. Vanishing of negative modes and exactness on a smaller tube -/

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
open Ueda Ueda.Geometry
open ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff
open ComplexGeometry.Atlas
variable (b : B.Pure 1)
namespace LinearModel

local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic AnalyticPicard
open OrderedCech.TopologicalComparison
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [Finite P.I]
  (h : P.IsUnitaryFlat) (l : PlaneCover P)

open scoped ANNS.ChapterIV.SmoothCurve.Logarithmic
open ANNS.ChapterIV.SmoothCurve.Line.InfinitesimalLayer

variable (u : P.I → Torus) {a : Edges P.U Torus} (p : Represents P a)

omit [CompactSpace X] [Finite P.I] in
/-- Taylor coefficients on a disc have no negative part, including after
passage to sheaf cohomology on the base. No genus hypothesis is needed. -/
theorem coeff_neg (i : ℕ) (x : HOne P (stageDisc i)) {n : ℤ} (hn : n < 0) :
    Line.coeff P u h (radial i) p l x n = 0 := by
  obtain ⟨F,f,rfl⟩ := formula P u h (radial i) p l x
  rw [coeff_formula]
  apply (f.coefficient_zero (cover P) (adjust_closed p.closed u) (radial i) n).mpr
  refine ⟨0,fun _ _ _ => analyticAt_const,?_⟩
  intro j k y hj hk
  simp only [Overlap.coefficients,Pi.zero_apply,mul_zero,sub_zero,
    (radial i).negative (f.hol.fiber hj hk) (zero_mem i) hn]

variable [ConnectedSpace X] (o : ¬ IsOfFinAddOrder (line P))

omit [Finite P.I] in
include o in
theorem exact_after_restriction (i : ℕ) (x : HOne P (stageDisc i)) (s : Radial D)
    (H : Overlap.Inside (stageDisc i) D (alpha P h)) :
    restrictOne P H.1 x = 0 ↔ ∀ n : ℕ,Line.coeff P u h (radial i) p l x n = 0 := by
  rw [coeff_criterion P u h (radial i) p o l x s H]
  refine ⟨fun f n => f n,fun f n => ?_⟩
  rcases n with n|n
  · exact f n
  exact coeff_neg P h l u p i x (Int.negSucc_lt_zero n)

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
