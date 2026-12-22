module

public import ANNS.ChapterIII.UniformDirControlMask
public import ANNS.ChapterIII.UniformDirControlGlobal

/-! # ANNS III.2.176. Dirichlet approximation fixed on any specified compact subset. -/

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

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable {c d : (X → ℝ) → ℝ} {K L : Set X}


namespace Controlled

variable [T2Space X] {η : X → ℝ}

theorem mask_total (hη : D.Test η) (hb : ∀ x,η x ∈ Icc (0:ℝ) 1)
    (hu : D.FiniteEnergy u) {M : ℝ} (hm : ∀ x,‖D.grad η x‖^2 ≤ M) (a : ℝ) :
    D.total (mask η u a) ≤ 2 * (D.total u + M * D.deviation (tsupport η) u a) := by
  have h₁ := (masked hη hu a).mem
  have h₂ := ((integrable_indicator_iff (isClosed_tsupport η).measurableSet).mpr
    (int hu hη.compact a)).const_mul M
  have h := integral_le ((memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mp h₁)
    ((memLp_two_iff_integrable_sq_norm hu.mem.aestronglyMeasurable).mp hu.mem)
    h₂ (mask_le hη hb hu hm a)
  rw [integral_const_mul,integral_indicator (isClosed_tsupport η).measurableSet] at h
  exact h

theorem relative [ConnectedSpace X] (hu : D.FiniteEnergy u)
    {Z : D.Hilbert} (hz : Z ∈ D.exactSpace) (he : ⇑Z =ᵐ[D.μ] D.grad u)
    (hk : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : X → ℝ, ∃ a : ℝ, D.Test v ∧ D.total (v-u) < ε ∧
      ∀ x ∈ K, v =ᶠ[𝓝 x] fun y => u y + a := by
  obtain ⟨η,hη⟩ := D.cutoff hk (subset_univ _) isOpen_univ
  obtain ⟨M,hM,hm⟩ := grad_bound hη.toTest
  obtain ⟨c,hc⟩ := poincare D
  obtain ⟨N,hN,hn⟩ := hc _ hη.compact
  have hp : 0 < 2*(1+M*N) := by positivity
  obtain ⟨v,hv,hl⟩ := small hu hz he (div_pos hε hp)
  let a := c (v-u)
  let w := v - η * ((v-u) - fun _ => a)
  have ht := (test_energy hv).sub hu
  have hw : D.Test w :=
    hv.sub (hη.toTest.mul_near (fun x _ => (ht.smooth x).sub (C.const D a)))
  refine ⟨w,a,hw,?_,fun x hx => ?_⟩
  · rw [show w-u = mask η (v-u) a from by unfold w mask; abel]
    apply lt_of_le_of_lt (mask_total hη.toTest hη.bound ht hm a)
    calc
      _ ≤ 2 * (D.total (v-u) + M * (N * D.total (v-u))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (hn _ ht) hM)) (by norm_num)
      _ = D.total (v-u) * (2*(1+M*N)) := by ring
      _ < ε := (lt_div_iff₀ hp).mp hl
  filter_upwards [hη.one _ hx] with y hy
  simp only [w,Pi.sub_apply,Pi.mul_apply,hy,Pi.one_apply,one_mul]
  ring

end Controlled

end Surface

end ANNS.ChapterIII.Uniformization
