module

public import ANNSUedaBridge.AffineConvex

/-! # ANNS V.4.10. A smooth local correction on the whole affine fiber. -/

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

variable {Z F W : H n → ℂ} {M R : ℝ}

def gap {E : Type} (q : E → ℂ) (t : E → ℝ) (M : ℝ) :=
  step M • (weight (sq 1 q) * t)

def localSum {E : Type} (q : E → ℂ) (t : E → ℝ) (M : ℝ) :=
  blend (root (sq 1 q)) (gap q t M)

theorem gap_pos (hm : 0 ≤ M) : 0 < gap q t M x ↔ 0 < t x := by
  change 0 < step M * (weight (sq 1 q) x * t x) ↔ _
  rw [mul_pos_iff_of_pos_left (step_pos hm),
    mul_pos_iff_of_pos_left (weight_pos (one_pos.trans_le (sq_pos _ _)))]

theorem gap_smooth {k : WithTop ℕ∞} (hq : ContDiffAt ℝ k q x)
    (ht : ContDiffAt ℝ k t x) (M : ℝ) : ContDiffAt ℝ k (gap q t M) x :=
  ((power_smooth (sq_smooth hq 1) (one_pos.trans_le (sq_pos q x)) (-(3/2))).mul
    ht).const_smul (step M)

theorem local_smooth {k : WithTop ℕ∞} (hk : k ≤ ∞) (hq : ContDiffAt ℝ k q x)
    (ht : ContDiffAt ℝ k t x) (M : ℝ) : ContDiffAt ℝ k (localSum q t M) x :=
  blend_smooth hk (root_smooth (sq_smooth hq 1) (one_pos.trans_le (sq_pos q x)))
    (gap_smooth hq ht M)

/-- The holomorphic coordinates Z,W must detect tangent vectors.
The base test uses only Z and F. No derivative of F has to be nonzero. -/
theorem local_positive (hq : Pluriharmonic.At q x)
    (e : q =ᶠ[𝓝 x] fun y => W y + conj (F y))
    (hw : AnalyticAt ℂ W x) (hz : AnalyticAt ℂ Z x) (hf : AnalyticAt ℂ F x)
    (hu : ‖Z x‖ ≤ 1) (hb : ‖F x‖ ≤ 1) (hm : 0 ≤ M) (hr : R ≤ 1)
    (hi : ∀ v, D Z x v = 0 → D W x v = 0 → v = 0) :
    (matrix (localSum q (base Z F M R) M) x).PosSemidef ∧
    (0 < base Z F M R x → (matrix (localSum q (base Z F M R) M) x).PosDef) := by
  have ht := base_smooth (Pluriharmonic.holomorphic hz).1 (Pluriharmonic.holomorphic hf).1 M R
  have hg := gap_smooth hq.1 ht M
  have hs := one_pos.trans_le (sq_pos q x)
  have h := root_smooth (sq_smooth hq.1 _) hs
  rw [← gap_pos (q := q) hm]
  apply blend_sign h hg (root_nonneg hq)
  intro j
  apply positive (h.add hg)
  intro v hv
  have u := base_test hz hf hu hb hm hr v (co_d e hw hf v)
  apply lt_of_lt_of_le _ (compensated hq ht hm u ((gap_pos hm).mp j).le)
  apply mul_pos (weight_pos hs)
  by_cases a : D Z x v = 0
  · have b : D q x v ≠ 0 := by rw [d_split e hw hf]; exact fun r => hv (hi v a r)
    have hb' := norm_pos_iff.mpr b
    have hh := step_pos hm
    unfold energy
    positivity
  have ha := norm_pos_iff.mpr a
  have hh := step_pos hm
  have hd := energy_pos q x v
  positivity

end Calculus

end
end ANNS.ChapterV.Affine
