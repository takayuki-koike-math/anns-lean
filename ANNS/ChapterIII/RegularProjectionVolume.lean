module

public import ANNS.ChapterIII.RegularMinorSeparation

/-! # ANNS III.2.96. Domination of the Gram determinant by finitely many bounded projections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Positivity Bidegree Bidegree.Frame
open scoped Matrix
variable {W : Set (H n →L[ℂ] H p)} {L : H n →L[ℂ] H p} {M : H p →L[ℂ] H n}

def jac (L : H n →L[ℂ] H p) (M : H p →L[ℂ] H n) :=
  Complex.normSq (LinearMap.det (L.comp M).toLinearMap)

theorem jac_nonneg (L : H n →L[ℂ] H p) (M : H p →L[ℂ] H n) :
    0 ≤ jac L M := Complex.normSq_nonneg _

theorem jac_minor (L : H n →L[ℂ] H p) (M : H p →L[ℂ] H n) :
    jac L M = Complex.normSq (onMinors L (minor M)) :=
  congrArg _ (minors_apply L M).symm

theorem finite_control (ho : IsOpen W) (hn : W.Nonempty) :
    ∃ F : Finset (H n →L[ℂ] H p), (∀ L ∈ F, L ∈ W) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ M : H p →L[ℂ] H n, J M ≤ c * ∑ L ∈ F, jac L M := by
  have h : ∀ v ∈ sphere (0 : Minor p n) 1, v ≠ 0 := by
    intro v hv e
    simp [e] at hv
  obtain ⟨F,hF,c,hc,he⟩ := cover_minors ho hn (isCompact_sphere _ _) h
  refine ⟨F,hF,c,hc,fun M => ?_⟩
  let v := minor M
  change energy v ≤ _
  by_cases hv : v = 0
  · rw [hv,show energy (0 : Minor p n) = 0 by simp [energy]]
    exact mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => jac_nonneg _ _)
  let a : ℂ := (‖v‖ : ℂ)⁻¹
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h₁ : a • v ∈ sphere (0 : Minor p n) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul]
    simp [a,inv_mul_cancel₀ hv']
  obtain ⟨L,hl,he'⟩ := he _ h₁
  rw [energy_smul,onMinors_smul,map_mul,mul_left_comm c] at he'
  have ha : 0 < Complex.normSq a := Complex.normSq_pos.mpr (by simp [a,hv'])
  apply (lt_of_mul_lt_mul_left he' ha.le).le.trans
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [show Complex.normSq (onMinors L v) = jac L M from (jac_minor _ _).symm]
  exact Finset.single_le_sum (f := fun L => jac L M) (fun L _ => jac_nonneg _ _) hl

theorem controlled_projections (ha : AnalyticSetAt A x) (hx : x ∈ A)
    (hd : ringKrullDim (Oka.Third.LocalRing A x) = p) :
    ∃ U ∈ 𝓝 x, ∃ (k : ℕ) (F : Finset (H n →L[ℂ] H p)) (c : ℝ), 0 < c ∧
      (∀ L ∈ F, ∀ y, Few (Points L (A ∩ U) y) k) ∧
      ∀ M : H p →L[ℂ] H n, J M ≤ c * ∑ L ∈ F, jac L M := by
  obtain ⟨U,hU,k,W,ho,hn,h⟩ := projections ha hx hd
  obtain ⟨F,hF,c,hc,he⟩ := finite_control ho hn
  exact ⟨U,hU,k,F,c,hc,fun L hL => h L (hF L hL),he⟩

end ANNS.ChapterIII.RegularIntegration

