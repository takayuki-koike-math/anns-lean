module

public import ANNS.ChapterIII.DescentRetraction

/-! # Descent on a convex set with Lipschitz derivative -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff NNReal
namespace ANNS.ChapterIII.Descent

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {a x y : E} {s : ℝ} {V : Set E} {K : ℝ≥0}

omit [CompleteSpace E] in
theorem quadratic_error (hv : Convex ℝ V) (hd : ∀ z ∈ V,DifferentiableAt ℝ f z)
    (hl : LipschitzOnWith K (fderiv ℝ f) V) (hx : x ∈ V) (hy : y ∈ V) :
    f y - f x - fderiv ℝ f x (y-x) ≤ K * ‖y-x‖ * ‖y-x‖ := by
  let A := fderiv ℝ f x
  let g := fun z => f z - A z
  let B := V ∩ closedBall x (dist y x)
  have hb : Convex ℝ B := hv.inter (convex_closedBall _ _)
  have h (z : E) (hz : z ∈ B) :
      HasFDerivAt g (fderiv ℝ f z - A) z := (hd z hz.1).hasFDerivAt.sub A.hasFDerivAt
  have hh (z : E) (hz : z ∈ B) : ‖fderiv ℝ g z‖ ≤ K * ‖y-x‖ := by
    rw [(h z hz).fderiv,← dist_eq_norm,← dist_eq_norm]
    exact (hl.dist_le_mul _ hz.1 _ hx).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz.2) K.coe_nonneg)
  have hu := hb.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (h z hz).differentiableAt) hh
    (show x ∈ B from ⟨hx,mem_closedBall_self dist_nonneg⟩)
    (show y ∈ B from ⟨hy,mem_closedBall.mpr le_rfl⟩)
  have he := (Real.le_norm_self _).trans hu
  dsimp only [g,A] at he
  rw [map_sub]
  linarith

def move (s : ℝ) (f : E → ℝ) (x : E) := x - s • gradient f x

theorem grad_norm (f : E → ℝ) (x : E) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map _

theorem move_dist (hs : 0 < s) (f : E → ℝ) (x : E) :
    dist (move s f x) x = s * ‖fderiv ℝ f x‖ := by
  rw [dist_eq_norm,move,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_eq_abs,abs_of_pos hs,grad_norm]

theorem descent (hv : Convex ℝ V) (hd : ∀ z ∈ V,DifferentiableAt ℝ f z)
    (hl : LipschitzOnWith K (fderiv ℝ f) V) (hs : 0 < s) (hk : 2*(K:ℝ)*s ≤ 1)
    (hx : x ∈ V) (hy : move s f x ∈ V) :
    dist (move s f x) x * ‖fderiv ℝ f x‖ ≤ 2*(f x-f (move s f x)) := by
  have ht := quadratic_error hv hd hl hx hy
  have he : fderiv ℝ f x (move s f x-x) = -(s * ‖fderiv ℝ f x‖ ^ 2) := by
    rw [move,sub_right_comm,sub_self,zero_sub,map_neg,map_smul,
      ← inner_gradient_left,real_inner_self_eq_norm_sq,grad_norm,smul_eq_mul]
  rw [he,← dist_eq_norm,move_dist hs] at ht
  rw [move_dist hs]
  linarith [mul_le_mul_of_nonneg_right hk (mul_nonneg hs.le (sq_nonneg ‖fderiv ℝ f x‖))]

end ANNS.ChapterIII.Descent
