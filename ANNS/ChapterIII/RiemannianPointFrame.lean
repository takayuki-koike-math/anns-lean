module

public import ANNS.ChapterIII.RiemannianHermitianPair

/-! # ANNS III.2.107. The intrinsic metric in the point frame and its bounded unit ball -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

open Atlas Atlas.Pure
variable {A : Atlas X} (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n} {x : X}

variable {h}

open Manifold Bundle Bornology
open scoped Bundle InnerProductSpace

namespace Metric

variable (a : Metric h)
local notation "T" => 𝓘(ℝ,H n)

theorem real_bounded (M : Mat n) (hp : M.PosDef) :
    IsVonNBounded ℝ {u : H n | OneOne.g M u u < 1} := by
  let G := fun (_ : Unit) (v : H n) ↦ OneOne.g M v v
  have hc : ContinuousOn (Function.uncurry G) ((univ : Set Unit) ×ˢ univ) :=
    ((continuous_const (y := realMatrix M)).clm_apply continuous_snd |>.clm_apply
      continuous_snd).continuousOn
  have hm (v : H n) (d : ℝ) : G () ((d : ℂ) • v) = d^2 * G () v := by
    simp only [G,Complex.coe_smul,g_left,g_right]
    ring
  obtain ⟨C,hC,he⟩ := HolBundle.Presentation.Hodge.DisplayProbe.compact_metric
    isCompact_univ G hc (fun _ _ _ ↦ g_pos hp _) (fun _ _ ↦ hm)
  refine (NormedSpace.isVonNBounded_ball ℝ (H n) (C+1)).subset ?_
  intro v hv
  have hd : ‖v‖ ^ 2 ≤ C := (he () (mem_univ _) v).trans
    (mul_le_of_le_one_right hC (show G () v < 1 from hv).le)
  rw [Metric.mem_ball,dist_zero_right]
  nlinarith [sq_nonneg (‖v‖ - 1)]

def atPoint (x : X) :
    letI := h.charted
    TangentSpace T x →L[ℝ] TangentSpace T x →L[ℝ] ℝ :=
  letI := h.charted
  let e := (tangentSpaceCastModel T x).symm
  e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (realMatrix (a.val x))

theorem atPoint_eq (x : X) :
    letI := h.charted
    ∀ u v, a.atPoint x u v = a.realPair x u v := by
  let := h.charted
  exact fun _ _ ↦ rfl

theorem atPoint_bounded (x : X) :
    letI := h.charted
    IsVonNBounded ℝ {u : TangentSpace T x | a.atPoint x u u < 1} := by
  let := h.charted
  let e := tangentSpaceCastModel T x
  refine ((real_bounded (a.val x) (a.property.1 x)).image e.symm.toContinuousLinearMap).subset ?_
  exact fun u hu ↦ ⟨e u,hu,e.symm_apply_apply u⟩

theorem coordinate_inner (p y : X) (hy : y ∈ (h.coord p).source) :
    letI := h.charted
    letI := h.real 1
    let e := (trivializationAt (H n) (TangentSpace T) p).symmL ℝ y
    ∀ u v, a.atPoint y (e u) (e v) =
      realMatrix (h.matrixIn a.val (h.coord p) (h.coord p y)) u v := by
  let := h.charted
  let := h.real 1
  intro e u v
  unfold e
  rw [TangentBundle.symmL_trivializationAt_eq_core hy]
  change OneOne.g (a.val y) (tangentCoordChange T p y y u) (tangentCoordChange T p y y v) =
    OneOne.g (h.matrixIn a.val (h.coord p) (h.coord p y)) u v
  rw [matrixIn,toPoint,(h.coord p).left_inv hy,
    h.real_velocity (p := p) (q := y) ⟨hy,h.mem y⟩,g_eq,g_eq,h_pull]
  change 2 * (OneOne.h (a.val y) (h.velocity p y y u) (h.velocity p y y v)).re = _
  rw [← h.velocity_matrix,← h.velocity_matrix]

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
