module

public import ANNSUedaBridge.WeldingContractible

/-! # ANNS III.3.11. Exterior conformal mapping with infinity fixed. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}

open ANNS.ChapterIII

def reciprocal (G : ℂ → ℂ) (z : ℂ) := (G z⁻¹)⁻¹

theorem to_zero : Tendsto Inv.inv (cocompact ℂ) (𝓝[≠] (0:ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  filter_upwards [(isCompact_singleton (x:=(0:ℂ))).compl_mem_cocompact] with z hz
  exact inv_ne_zero hz

theorem inv_small (hz : z ∈ ocean) : z⁻¹ ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff,norm_inv]
  exact inv_lt_one_of_one_lt₀ hz

theorem ocean_ne (hz : z ∈ ocean) : z ≠ 0 :=
  norm_ne_zero_iff.mp (zero_lt_one.trans hz).ne'

theorem inv_large (hz : z ∈ ball (0:ℂ) 1) (w : z ≠ 0) : z⁻¹ ∈ ocean := by
  change 1 < ‖z⁻¹‖
  rw [norm_inv]
  exact one_lt_inv₀ (norm_pos_iff.mpr w) |>.mpr (mem_ball_zero_iff.mp hz)

theorem reciprocal_infinity (p : AnalyticAt ℂ G 0) (q : G 0 = 0)
    (i : InjOn G (ball 0 1)) :
    Tendsto (reciprocal G) (cocompact ℂ) (cocompact ℂ) := by
  have w : Tendsto G (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [q] using p.continuousAt.continuousWithinAt (s:={(0:ℂ)}ᶜ) |>.tendsto
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (0:ℂ) zero_lt_one)] with z hz j
    exact fun e => hz (i j (mem_ball_self zero_lt_one) ((show G z = 0 from e).trans q.symm))
  exact inv_limit.comp (w.comp to_zero)

theorem reciprocal_hol (p : AnalyticOnNhd ℂ G (ball 0 1))
    (n : ∀ z ∈ ocean, G z⁻¹ ≠ 0) : AnalyticOnNhd ℂ (reciprocal G) ocean := by
  intro z hz
  exact ((p _ (inv_small hz)).comp (analyticAt_id.inv (ocean_ne hz))).inv (n z hz)

end Welding
end
end ANNS.ChapterIII.Dynamics
