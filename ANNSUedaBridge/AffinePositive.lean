module

public import ANNSUedaBridge.AffineTest
public import ANNS.ChapterIII.StrictHessian

/-! # ANNS V.4.10. From scalar Levi inequalities to strict plurisubharmonicity. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open Wirtinger Levi UedaLevi Plurisubharmonic Plurisubharmonic.Strict
open scoped ComplexOrder
namespace Calculus
variable {x v : H n} {q : H n → ℂ} {s t : H n → ℝ}

theorem herm (h : ContDiffAt ℝ 2 s x) : (matrix s x).IsHermitian :=
  hessian_real (rc_smooth h) (Eventually.of_forall fun _ => Complex.conj_ofReal _)

theorem real_line (h : ContDiffAt ℝ 2 s x) (v : H n) :
    OneOne.h (matrix s x) v v = ↑(value s x v) := by
  change OneOne.h (hessian (rc s) x) v v = _
  rw [← levi_matrix (rc_smooth h)]
  apply Complex.ext
  · rfl
  have he := congrArg Complex.im (real_pair h v v)
  rw [Complex.conj_im] at he
  rw [Complex.ofReal_im]
  linarith

theorem nonnegative (h : ContDiffAt ℝ 2 s x) (hp : ∀ v, 0 ≤ value s x v) :
    (matrix s x).PosSemidef := by
  apply (OneOne.lines_iff_posSemidef (herm h)).mp
  intro v
  rw [real_line h]
  exact Complex.nonneg_iff.mpr ⟨hp v,rfl⟩

theorem positive (h : ContDiffAt ℝ 2 s x) (hp : ∀ v, v ≠ 0 → 0 < value s x v) :
    (matrix s x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (herm h)
  intro v hv
  have e : 0 < OneOne.h (matrix s x) (star v) (star v) := by
    rw [real_line h]
    exact Complex.pos_iff.mpr ⟨hp (star v) (by simpa using hv),rfl⟩
  rwa [OneOne.h_matrix,star_star] at e

theorem root_nonneg (hq : Pluriharmonic.At q x) :
    (matrix (root (sq 1 q)) x).PosSemidef := by
  have h := one_pos.trans_le (sq_pos q x)
  apply nonnegative (root_smooth (sq_smooth hq.1 _) h)
  exact fun v => (mul_nonneg (weight_pos h).le (div_nonneg (energy_pos q x v) (by norm_num))).trans (lower hq v)

end Calculus

end
end ANNS.ChapterV.Affine
