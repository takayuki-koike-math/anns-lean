module

public import ANNS.ChapterIII.SmoothStarAction
public import ANNS.ChapterIII.PlaneParts

/-! # ANNS III.2.105. Compactly supported Wirtinger derivatives on arbitrary open subsets of complex space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open TopologicalSpace Filter Set
open WithFrame.Connection

variable {U V : Opens (H n)} {x : H n} {a : H n → Mat n}
    {P Q : Mat n → Module.End ℂ (Alg n)}


open MeasureTheory
variable {K : Set (H n)}

theorem derivative_integral (f : H n → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (v : H n) : Integrable (fun z ↦ fderiv ℝ f z v) ∧ (∫ z, fderiv ℝ f z v) = 0 := by
  have ht : Continuous (fun z ↦ fderiv ℝ f z v) :=
    (hf.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hi : Integrable (fun z ↦ fderiv ℝ f z v) := ht.integrable_of_hasCompactSupport
    ((hc.fderiv ℝ).comp_left (g := fun a : H n →L[ℝ] ℂ ↦ a v) rfl)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := MeasureTheory.volume)
    (f := f) (g := fun _ : H n ↦ (1:ℂ)) (v := v)
    (by simp only [mul_one]; exact hi) (by simp)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun z _ ↦ hf.differentiable (by simp) z) (fun _ _ ↦ differentiableAt_const _)
  exact ⟨hi,by simpa using he.symm⟩

theorem scalar_integral (f : Scalar U) (hk : IsCompact K) (he : K ⊆ U)
    (hf : ∀ z ∈ U, z ∉ K → f.val z = 0) (v : H n) :
    Integrable (direction U v f).val ∧ (∫ z, (direction U v f).val z) = 0 := by
  have hz (z : H n) (hx : z ∉ K) : f.val z = 0 := by
    by_cases hu : z ∈ U
    · exact hf z hu hx
    · exact f.property.2 z hu
  have hev (z : H n) (hx : z ∉ K) : f.val =ᶠ[𝓝 z] (fun _ ↦ 0) :=
    (hk.isClosed.isOpen_compl.eventually_mem hx).mono hz
  have hs : ContDiff ℝ ∞ f.val := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hu : z ∈ U
    · exact scalar_smooth f hu
    · exact contDiffAt_const.congr_of_eventuallyEq (hev z (mt (@he z) hu))
  have hc : HasCompactSupport f.val :=
    HasCompactSupport.intro hk hz
  have h : (direction U v f).val = (fun z ↦ fderiv ℝ f.val z v) := by
    funext z
    by_cases hu : z ∈ U
    · exact (direction_eq f v hu).self_of_nhds
    · rw [(direction U v f).property.2 z hu,(hev z (mt (@he z) hu)).fderiv_eq]
      simp
  rw [h]
  exact derivative_integral _ hs hc v

theorem partial_integral (f : Scalar U) (hk : IsCompact K) (he : K ⊆ U)
    (hf : ∀ z ∈ U, z ∉ K → f.val z = 0) (s : Side) (i : Fin n) :
    Integrable (partialOp (direction U) s i f).val ∧
      (∫ z, (partialOp (direction U) s i f).val z) = 0 := by
  obtain ⟨hi,hi'⟩ := scalar_integral f hk he hf (OneOne.e i)
  obtain ⟨hj,hj'⟩ := scalar_integral f hk he hf (I • OneOne.e i)
  have h : (partialOp (direction U) s i f).val =
      fun z ↦ (1/2:ℂ) * ((direction U (OneOne.e i) f).val z +
        phaseD s * (direction U (I • OneOne.e i) f).val z) := rfl
  rw [h]
  exact ⟨(hi.add (hj.const_mul _)).const_mul _,by
    rw [integral_const_mul,integral_add hi (hj.const_mul _),integral_const_mul,hi',hj']
    ring⟩

end ANNS.ChapterIII.Bidegree.FiberHodge
