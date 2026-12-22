module

public import ANNSUedaBridge.AffinePasting

/-! # ANNS V.4.10. Uniform size of a global piece. -/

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

variable {D : Bundle A B J} {p : Gauge D} {x t : X} {y : Y}
open Calculus
open scoped ComplexOrder
namespace Gauge
namespace Frame.Window
variable {S : Frame p x} (T : Window S)

theorem size (y : Y) : p.ψ y ≤ T.piece y ∧ T.piece y ≤ p.ψ y + (1 + 2 * step T.M) := by
  have hc := step_pos T.nonneg
  by_cases hy : D.π y ∈ T.K
  · have ht : T.test (D.π y) ≤ 2 := by
      change 1 + ‖S.Z (D.π y)‖^2 + -T.M * ‖S.F (D.π y)‖^2 ≤ 2
      nlinarith [(T.small _ hy).1,norm_nonneg (S.Z (D.π y)),
        mul_nonneg T.nonneg (sq_nonneg ‖S.F (D.π y)‖)]
    let a := gap (p.q S.P.i) (T.test ∘ D.π) T.M y
    have hb : a ≤ step T.M * 2 :=
      mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left ht
        (weight_pos (one_pos.trans_le (sq_pos (p.q S.P.i) y))).le)
        (mul_le_of_le_one_left (by norm_num) (weight_le (sq_pos _ _)))) hc.le
    have hk : QConvexity.Flatten.cut 0 a ≤ step T.M * 2 := by
      rcases le_or_gt a 0 with h|h
      · rw [QConvexity.Flatten.flat h];positivity
      exact (cut_bound h.le).trans hb
    rw [T.formula hy]
    change p.ψ y ≤ p.Φ y + QConvexity.Flatten.cut 0 a ∧
      p.Φ y + QConvexity.Flatten.cut 0 a ≤ _
    exact ⟨(p.lower y).trans (le_add_of_nonneg_right (QConvexity.Flatten.nonnegative _ _)),
      by linarith [p.upper_phi y]⟩
  rw [piece,ite_eq_right hy]
  exact ⟨p.lower y,by linarith [p.upper_phi y]⟩

end Frame.Window
end Gauge

end
end ANNS.ChapterV.Affine
