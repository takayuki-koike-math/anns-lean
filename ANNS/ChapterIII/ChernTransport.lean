module

public import ANNS.ChapterIII.BundleSheafIso
public import ANNS.ChapterIII.ChernRepresentative
public import ANNS.ChapterIII.UnitaryFlatCurvature

/-! # ANNS III.2.131. A holomorphic isomorphism carries each chosen basis and each continuous transition unit to the new line -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000


namespace ChernInvariance
variable [TopologicalSpace (TotalSpace (H 1) V)] {L : Presentation A V 1}
    {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H 1) W)] {Q : Presentation A W 1}
    (e : L.Iso Q) (a b : L.Display)


def moveFrame (f : L.Frame T) : Q.Frame T where
  basis y := (f.basis y).map (e.val y.val)
  sections j := Atlas.Regular.comp e.property (f.sections j)

def move : Q.Display where
  chart := a.chart
  admitted := a.admitted
  T := a.T
  frame := moveFrame e a.frame
  base := a.base
  source := a.source
  valid := a.valid

theorem move_vector (ha : x ∈ a.base) :
    (move e a).basisVector x 0 = e.val x (a.basisVector x 0) := by
  rw [Display.basisVector,Display.basisVector,(move e a).frame.column ((move e a).valid ha),
    a.frame.column (a.valid ha)]
  exact Module.Basis.map_apply _ _ _

theorem move_unit (ha : x ∈ a.base) (hb : x ∈ b.base) :
    a.transitionUnit b x = (move e a).transitionUnit (move e b) x := by
  apply Units.ext
  rw [Display.unit_value _ _ ha hb,Display.unit_value (move e a) (move e b) ha hb]
  apply smul_left_injective ℂ (Metric.frame_ne (move e a) ha)
  have t := Metric.frame_span (move e a) ha ((move e b).basisVector x 0)
  change _ = (move e a).coefficient (move e b) 0 0 x • _ at t
  dsimp only
  rw [← t,move_vector e a ha,move_vector e b hb,← map_smul]
  exact congrArg (e.val x) (Metric.frame_span a ha (b.basisVector x 0)).symm

def atPoint (L : Presentation A V 1) (x : X) := (L.displays_cover x).choose

def refinement : CousinData.Change L.frameCocycle Q.frameCocycle X where
  W x := (atPoint L x).base
  opened x := (atPoint L x).base.isOpen
  cover x := ⟨x,(L.displays_cover x).choose_spec⟩
  l := atPoint L
  r x := move e (atPoint L x)
  left _ := Set.Subset.rfl
  right _ := Set.Subset.rfl
  ψ _ _ := 1
  cont _ := continuousOn_const

include e in
theorem gauge : CousinData.GaugeRelated L.frameCocycle Q.frameCocycle := by
  refine ⟨refinement e,?_⟩
  intro u v x ha hb
  let a := atPoint L u
  let b := atPoint L v
  change 1 * a.transitionUnit b x * 1⁻¹ = (move e a).transitionUnit (move e b) x
  rw [one_mul,inv_one,mul_one,move_unit e a b ha hb]

open OrderedCech OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

variable [T2Space X] [ParacompactSpace X]

include e in
theorem c1_eq : c1 (X := TopCat.of X) L = c1 (X := TopCat.of X) Q :=
  (ContinuousAtlas.chern_eq_iff_gauge _ _).mpr (gauge e)

include e in
theorem realC1_eq : realC1 (X := TopCat.of X) L = realC1 (X := TopCat.of X) Q := by
  unfold realC1
  rw [c1_eq e]

theorem zero (u : L.IsUnitaryFlat) : realC1 (X := TopCat.of X) L = 0 := by
  have he : u.metric.chernCocycle ⊤ = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext a
    change (u.metric.chernReal ⊤).val a = 0
    rw [Metric.chernReal_apply,u.theta_zero,Matrix.zero_apply,smul_zero]
  rw [← Metric.proposition_2_22 (X := TopCat.of X) u.metric,Metric.realClass,he,map_zero,map_zero]

end ChernInvariance

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
