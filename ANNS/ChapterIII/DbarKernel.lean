module

public import ANNS.ChapterIII.KernelEquivalence
public import ANNS.ChapterIII.SmoothDbar
public import Mathlib.Analysis.Complex.Conformal

/-! # ANNS III.1, p.365. The kernel of ∂̄ with the full C∞ topology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

namespace ANNS.ChapterIII.Holomorphic

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Set Filter
open scoped Topology ContDiff

variable {n : ℕ} {V : Opens (H n)}

attribute [local instance] loc

open SmoothFunctions Topology

variable (K : CompactCover (V : Set (H n))) (hK : K.CoversLocally)

open OneOne Wirtinger

theorem separate_of_Db {f : H n → ℂ} {x : H n} (hf : DifferentiableAt ℝ f x)
    {i : Fin n} (hz : Db f x (e i) = 0) :
    DifferentiableAt ℂ (fun t : ℂ ↦ f (x + Pi.single i t)) 0 := by
  let L := (ContinuousLinearMap.toSpanSingleton ℂ (e i)).restrictScalars ℝ
  have he : (fun t : ℂ ↦ f (x + Pi.single i t)) = f ∘ (fun t ↦ x + L t) := by
    funext t
    have he : Pi.single i t = L t := by
      change Pi.single i t = t • e i
      ext j
      by_cases h : j = i <;> simp [e,h]
    rw [he];rfl
  have hd := (show HasFDerivAt f (fderiv ℝ f x) (x + L 0) by
    rw [map_zero,add_zero]; exact hf.hasFDerivAt).comp (0:ℂ) (L.hasFDerivAt.const_add x)
  rw [he,differentiableAt_complex_iff_differentiableAt_real,and_iff_right hd.differentiableAt,
    hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  have h1 : L 1 = e i := one_smul ℂ _
  have hI : L I = I • e i := rfl
  rw [h1,hI,smul_eq_mul]
  rw [Db,div_eq_zero_iff,or_iff_left (by norm_num : (2:ℂ) ≠ 0)] at hz
  have h := congrArg (fun t ↦ I * t) hz
  simp only [mul_add,← mul_assoc,I_mul_I,neg_one_mul,mul_zero] at h
  linear_combination -h

theorem kernel_iff (h : K.CoversLocally) (f : Space V.isOpen K) :
    dbar K h f = 0 ↔ AnalyticOnNhd ℂ f.val V := by
  constructor
  · intro he
    apply (Hartogs.separate_iff_analytic V.isOpen).mp
    intro x hx i
    apply separate_of_Db ((f.property.1.differentiableOn (by simp)).differentiableAt
      (V.isOpen.mem_nhds hx))
    rw [← dbar_apply K h f i hx,he];rfl
  · intro hf
    funext i
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ V
    · rw [dbar_apply K h f i hx,Db_holomorphic (hf x hx).differentiableAt]
      rfl
    · exact (dbar K h f i).property.2 x hx

theorem ker_dbar (h : K.CoversLocally) :
    LinearMap.ker (dbar K h).toLinearMap = analyticKernel K := by
  ext f
  exact (kernel_iff K h f).trans (mem_kernel K).symm

def kerDbarEquiv (h : K.CoversLocally) :
    LinearMap.ker (dbar K h).toLinearMap ≃L[ℂ] AlgebraOn V :=
  (ContinuousLinearEquiv.ofEq _ _ (ker_dbar K h)).trans (kernelEquiv K h)

end ANNS.ChapterIII.Holomorphic
