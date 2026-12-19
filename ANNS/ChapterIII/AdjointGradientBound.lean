module

public import ANNS.ChapterIII.ChernGradientBound

/-! # ANNS III.2.107. Green's identity gives the same small error on the formal adjoint -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

namespace ChernPart

variable {g h} {l : ℕ} (T : ChernPart g h p q k l)

set_option backward.defeqAttrib.useBackward true
variable (c : Cutoff P) {ε : ℝ}

theorem gradient_D (hc : Small g ε c.val) (hε : 0 ≤ ε) (u : Tests P p q) :
    ‖scalarMap g h c.toMultiplier k l (embed g h k l (T.D u)) -
      embed g h k l (T.D (scalarTest c.smooth p q u))‖ ≤ ε * ‖embed g h p q u‖ := by
  rw [scalarMap_apply,norm_sub_rev]
  have he := T.comm_bound c hc hε u
  rw [comm,_root_.map_sub (embed g h k l) (T.D (scalarTest c.smooth p q u))
    (scalarTest c.smooth k l (T.D u))] at he
  exact he

theorem transpose_error (u : Tests P p q) (v : Tests P k l) :
    ⟪embed g h p q u,embed g h p q
       (scalarTest c.smooth p q (T.B v) - T.B (scalarTest c.smooth k l v))⟫_ℂ =
      ⟪embed g h k l (T.comm c.smooth u),embed g h k l v⟫_ℂ := by
  have hc : P.SmoothOn ⊤ (fun y ↦ conj (c.val y : ℂ)) := by
    simp only [Complex.conj_ofReal]
    exact c.smooth
  have he := T.splitB c.smooth hc u v
  simp only [Complex.conj_ofReal] at he
  rw [_root_.map_sub (embed g h p q) (scalarTest c.smooth p q (T.B v))
    (T.B (scalarTest c.smooth k l v)),inner_sub_right,he,sub_sub_cancel]

theorem gradient_B (hc : Small g ε c.val) (hε : 0 ≤ ε) (v : Tests P k l) :
    ‖scalarMap g h c.toMultiplier p q (embed g h p q (T.B v)) -
      embed g h p q (T.B (scalarTest c.smooth k l v))‖ ≤ ε * ‖embed g h k l v‖ := by
  let u := scalarTest c.smooth p q (T.B v) - T.B (scalarTest c.smooth k l v)
  rw [scalarMap_apply,← _root_.map_sub (embed g h p q) (scalarTest c.smooth p q (T.B v))
    (T.B (scalarTest c.smooth k l v))]
  change ‖embed g h p q u‖ ≤ _
  rcases (norm_nonneg (embed g h p q u)).eq_or_lt with he|he
  · rw [← he]
    positivity
  apply le_of_mul_le_mul_left _ he
  rw [← sq,← inner_self_eq_norm_sq (𝕜 := ℂ),T.transpose_error c,
    mul_left_comm,← mul_assoc]
  refine (Complex.re_le_norm _).trans ?_
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (T.comm_bound c hc hε u) (norm_nonneg _))

end ChernPart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
