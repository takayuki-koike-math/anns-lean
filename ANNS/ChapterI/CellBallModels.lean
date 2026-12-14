module

public import ANNS.ChapterI.ConvexCells
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Tactic

/-! # Real ball models for finite-dimensional cells

The single ambient homeomorphism preserves the open ball, closed ball
and boundary sphere. Thus changing from complex coordinates to the
max-norm real ball in mathlib's CW definition does not change attaching maps.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric

namespace ANNS.Cells

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]

theorem exists_ball_homeomorph (e : E ≃L[ℝ] F) :
    ∃ h : E ≃ₜ F, h '' ball 0 1 = ball 0 1 ∧
      h '' closedBall 0 1 = closedBall 0 1 ∧ h '' sphere 0 1 = sphere 0 1 := by
  let D : Set E := e.symm '' closedBall (0 : F) 1
  have hD : IsCompact D := (isCompact_closedBall (0 : F) 1).image e.symm.continuous
  have hc : Convex ℝ D := (convex_closedBall (0 : F) 1).linear_image e.symm.toLinearMap
  have hi : interior D = e.symm '' ball (0 : F) 1 := by
    change interior (e.symm.toHomeomorph '' closedBall (0 : F) 1) = _
    rw [← e.symm.toHomeomorph.image_interior, interior_closedBall _ one_ne_zero]
    rfl
  have hn : (interior D).Nonempty := by
    rw [hi]
    exact (nonempty_ball.mpr zero_lt_one).image e.symm
  obtain ⟨h, hC, hI, _⟩ := exists_cell_homeomorph hD hc hn
  let g : E ≃ₜ F := h.symm.trans e.toHomeomorph
  have gI : g '' ball 0 1 = ball 0 1 := by
    rw [← hI]
    change (h.symm.trans e.toHomeomorph) '' (h '' interior D) = _
    simp only [image_image, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rw [hi]
    simp
  have gC : g '' closedBall 0 1 = closedBall 0 1 := by
    rw [← hC]
    change (h.symm.trans e.toHomeomorph) '' (h '' D) = _
    simp only [image_image, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    change e.toHomeomorph '' (e.toHomeomorph.symm '' closedBall (0 : F) 1) = _
    simp
  refine ⟨g,gI,gC,?_⟩
  rw [← closedBall_sdiff_ball, ← closedBall_sdiff_ball,
    image_sdiff g.injective, gC, gI]

/-- A model with exactly d real coordinates and compatible boundary. -/
structure BallModel (E : Type*) [NormedAddCommGroup E] (d : ℕ) where
  equiv : (Fin d → ℝ) ≃ₜ E
  image_ball : equiv '' ball 0 1 = ball 0 1
  image_closedBall : equiv '' closedBall 0 1 = closedBall 0 1
  image_sphere : equiv '' sphere 0 1 = sphere 0 1

def BallModel.ofLinearEquiv {d : ℕ} (e : (Fin d → ℝ) ≃L[ℝ] F) : BallModel F d :=
  let h := exists_ball_homeomorph e
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩

/-- Complex n-space has real dimension exactly 2n. -/
def complexRealCoordinates (n : ℕ) : (Fin (2*n) → ℝ) ≃L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex,
    Nat.mul_comm])

/-- The actual real 2n-ball model used for the projective 2n-cell. -/
def complexBallModel (n : ℕ) : BallModel (Fin n → ℂ) (2*n) :=
  BallModel.ofLinearEquiv (complexRealCoordinates n)

end ANNS.Cells
