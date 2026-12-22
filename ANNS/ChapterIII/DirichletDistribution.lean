module

public import ANNS.ChapterIII.ClosedDistribution
public import ANNS.ChapterIII.PositiveTestRestriction
public import ANNS.ChapterIII.CurveChart

/-! # ANNS III.2.176. Regular distributions, almost everywhere equality, and the Weyl lemma. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open MeasureTheory Complex
open scoped ContDiff ENNReal

namespace Planar

variable {u v : ℂ → ℝ} {h : ℝ → ℝ}

open ComplexTangent TopologicalSpace Bidegree LocalDolbeault Plurisubharmonic.Representation
open OneOne Wirtinger Hypersurface
variable {n : ℕ} {Ω : Opens (H n)} {h₁ h₂ : H n → ℂ}

theorem regular_ae (h : LocallyIntegrableOn h₁ Ω volume) (k : LocallyIntegrableOn h₂ Ω volume)
    (he : regular volume Ω h₁ = regular volume Ω h₂) :
    h₁ =ᵐ[volume.restrict (Ω : Set (H n))] h₂ := by
  rw [← sub_ae_eq_zero]
  refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
    (Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h.sub k) ?_)
  intro g hg hk hs
  let ψ : RTest Ω := ⟨g,hg,hk,hs⟩
  let φ := complexify Ω ψ
  have hh : (fun x => g x • (h₁-h₂) x) = fun x => h₁ x * φ x - h₂ x * φ x := by
    funext x
    change g x • (h₁ x - h₂ x) = h₁ x * (g x : ℂ) - h₂ x * (g x : ℂ)
    rw [Complex.real_smul]
    ring
  rw [hh,integral_sub (regular_integrable _ h φ) (regular_integrable _ k φ),
    ← regular_apply volume h,← regular_apply volume k,he,sub_self]

theorem cr_of_tests {T : Current Ω} (ht : ∀ (i : Fin n) (φ : Test Ω),
    T (testDirection Ω (e i) φ) + I * T (testDirection Ω (I • e i) φ) = 0) : CR T := by
  intro i
  apply ContinuousLinearMap.ext
  intro φ
  rw [transposed]
  change -T ((1/2:ℂ) • (testDirection Ω (e i) φ + I • testDirection Ω (I • e i) φ)) = 0
  rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,ht,mul_zero,neg_zero]

theorem weyl_h (h : LocallyIntegrableOn h₁ Ω volume)
    (ht : ∀ (i : Fin n) (φ : Test Ω),
    (∫ x,h₁ x * fderiv ℝ φ x (e i)) + I * (∫ x,h₁ x * fderiv ℝ φ x (I • e i)) = 0) :
    ∃ k : H n → ℂ, AnalyticOnNhd ℂ k Ω ∧ h₁ =ᵐ[volume.restrict (Ω : Set (H n))] k := by
  have hc : CR (regular volume Ω h₁) := by
    apply cr_of_tests
    intro i φ
    rw [regular_apply volume h,regular_apply volume h,testDirection_eq,testDirection_eq]
    exact ht i φ
  obtain ⟨a,⟨ha,he⟩,_⟩ := hc.holomorphic
  exact ⟨a.val,ha,regular_ae h (coefficient_integrable a) he⟩

end Planar

end ANNS.ChapterIII.Uniformization
