module

public import ANNSUedaBridge.AffinePositive
public import ANNS.ChapterIII.FlatConvexFunction
public import ANNS.ChapterIII.LeviScalar

/-! # ANNS V.4.10. A smooth maximum with a flat side and a strict side. -/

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

open Wirtinger Levi UedaLevi Plurisubharmonic.Strict
open scoped ComplexOrder
namespace Calculus
variable {x v : H n} {q : H n → ℂ} {s t : H n → ℝ}

open QConvexity.Flatten Plurisubharmonic.Chain

theorem cut_slope (t : ℝ) : deriv (cut 0) t ≤ 1 := by
  rcases le_or_gt t 0 with h|h
  · rw [first_zero h];exact zero_le_one
  rw [first h,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one,add_comm]
  exact Real.add_one_le_exp _

theorem cut_bound {t : ℝ} (h : 0 ≤ t) : cut 0 t ≤ t := by
  rcases h.eq_or_lt with e|e
  · rw [flat e.ge,e]
  rw [above e,sub_zero]
  exact mul_le_of_le_one_right h (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

def blend {Z : Type} (s t : Z → ℝ) := s + (cut 0 ∘ t)

theorem blend_smooth {k : WithTop ℕ∞} (hk : k ≤ ∞)
    (hs : ContDiffAt ℝ k s x) (ht : ContDiffAt ℝ k t x) :
    ContDiffAt ℝ k (blend s t) x :=
  hs.add (((smooth 0).of_le hk).contDiffAt.comp x ht)

/-- Unlike a constant rounding width, the cutoff here works for arbitrarily
small gaps, including gaps tending to zero up an unbounded fiber. -/
theorem blend_sign (hs : ContDiffAt ℝ 2 s x) (ht : ContDiffAt ℝ 2 t x)
    (h : (matrix s x).PosSemidef) (h' : 0 < t x → (matrix (s+t) x).PosDef) :
    (matrix (blend s t) x).PosSemidef ∧ (0 < t x → (matrix (blend s t) x).PosDef) := by
  have hc : ContDiffAt ℝ 2 (cut 0) (t x) := ((smooth 0).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt
  rw [blend,matrix_add hs (hc.comp x ht),scalar_matrix ht hc]
  rcases le_or_gt (t x) 0 with h₀|h₀
  · rw [first_zero h₀,second_zero h₀,zero_smul,zero_smul,add_zero,add_zero]
    exact ⟨h,fun e => (e.not_ge h₀).elim⟩
  have hp := (Matrix.PosDef.posSemidef_add (h.smul (sub_nonneg.mpr (cut_slope (t x))))
    ((h' h₀).smul (first_pos h₀))).add_posSemidef
      ((rankOne_nonneg t x).smul (second_nonneg 0 (t x)))
  rw [matrix_add hs ht,smul_add,sub_smul,one_smul,← add_assoc,sub_add_cancel,
    add_assoc] at hp
  exact ⟨hp.posSemidef,fun _ => hp⟩

end Calculus

end
end ANNS.ChapterV.Affine
