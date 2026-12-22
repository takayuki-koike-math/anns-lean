module

public import ANNSUedaBridge.AffineCost

/-! # ANNS V.4.10. The holomorphic test R + |Z|² − M|F|². -/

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

open Wirtinger Levi UedaLevi
namespace Calculus
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z v : E} {q : E → ℂ} {s t : E → ℝ} {a ε : ℝ}


variable {Z F W : E → ℂ} {M R : ℝ}

def base (Z F : E → ℂ) (M R : ℝ) := sq R Z + (-M) • modulus F

theorem base_smooth {k : WithTop ℕ∞} (hZ : ContDiffAt ℝ k Z z)
    (hf : ContDiffAt ℝ k F z) (M R : ℝ) : ContDiffAt ℝ k (base Z F M R) z :=
  (sq_smooth hZ _).add ((smooth_modulus hf).const_smul (-M))

theorem d_anti (h : AnalyticAt ℂ F z) (v : E) : D (co F) z v = 0 := by
  unfold co
  rw [D_conj (h.differentiableAt.restrictScalars ℝ),Db_holomorphic h.differentiableAt,map_zero]

theorem modulus_value (h : AnalyticAt ℂ F z) (v : E) :
    value (modulus F) z v = ‖D F z v‖^2 := by
  have e := sq_value (Pluriharmonic.holomorphic h) 0 v
  simpa only [energy,d_anti h,show sq 0 F = modulus F from funext fun _ => zero_add _,
    norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using e

theorem formD_bound (h : AnalyticAt ℂ F z) (hF : ‖F z‖ ≤ 1) (R : ℝ) (v : E) :
    ‖formD (sq R F) z v‖ ≤ ‖D F z v‖ := by
  rw [d_sq (h.differentiableAt.restrictScalars ℝ),d_anti h,mul_zero,add_zero,norm_mul,
    Complex.norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) hF

theorem co_d (h : q =ᶠ[𝓝 z] fun y => W y + conj (F y))
    (hw : AnalyticAt ℂ W z) (hf : AnalyticAt ℂ F z) (v : E) :
    D (co q) z v = D F z v := by
  have e : co q =ᶠ[𝓝 z] fun t => co W t + F t := by
    filter_upwards [h] with t ht
    rw [co,ht,map_add,starRingEnd_self_apply,co]
  rw [D_congr e,d_add ((smooth_co (Pluriharmonic.holomorphic hw).1).differentiableAt
    (by norm_num)) (hf.differentiableAt.restrictScalars ℝ),d_anti hw,zero_add]

theorem d_split (h : q =ᶠ[𝓝 z] fun y => W y + conj (F y))
    (hw : AnalyticAt ℂ W z) (hf : AnalyticAt ℂ F z) (v : E) :
    D q z v = D W z v := by
  change q =ᶠ[𝓝 z] fun t => W t + co F t at h
  rw [D_congr h,d_add (hw.differentiableAt.restrictScalars ℝ)
    ((smooth_co (Pluriharmonic.holomorphic hf).1).differentiableAt
    (by norm_num)),d_anti hf,add_zero]

theorem base_test (hz : AnalyticAt ℂ Z z) (hf : AnalyticAt ℂ F z)
    (hu : ‖Z z‖ ≤ 1) (hb : ‖F z‖ ≤ 1) (hm : 0 ≤ M) (hr : R ≤ 1) (v : E)
    (he : D (co q) z v = D F z v) :
    Test q (base Z F M R) z v ‖D Z z v‖ M := by
  have h := (Pluriharmonic.holomorphic hz).1
  have k := (Pluriharmonic.holomorphic hf).1
  have hd := sq_smooth h R
  have hk := smooth_modulus k
  have hs : ContDiffAt ℝ 2 ((-M) • modulus F) z := hk.const_smul (-M)
  constructor
  · change R + ‖Z z‖^2 + -M * ‖F z‖^2 ≤ 2
    nlinarith [norm_nonneg (Z z),mul_nonneg hm (sq_nonneg ‖F z‖)]
  · have ht := formD_bound hf hb 0 v
    rw [show sq 0 F = modulus F from funext fun _ => zero_add _] at ht
    rw [base,formD_plus (hd.differentiableAt (by decide)) (hs.differentiableAt (by decide)),
      formD_scaled (hk.differentiableAt (by decide)),he]
    refine (norm_add_le _ _).trans (add_le_add (formD_bound hz hu R v) ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left ht hm
  · rw [base,plus hd hs,scaled hk,sq_value (Pluriharmonic.holomorphic hz),energy,
      d_anti hz,modulus_value hf,he]
    simp [sub_eq_add_neg]

end Calculus

end
end ANNS.ChapterV.Affine
