module

public import ANNS.ChapterIII.UniformDirControlMeans

/-! # ANNS III.2.176. Energy as squared distance in the Hilbert space of differential fields. -/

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

theorem test_energy (hv : D.Test v) : D.FiniteEnergy v := ⟨hv.smooth,hv.mem⟩

theorem total_eq {Y : D.Hilbert} (h : ⇑Y =ᵐ[D.μ] D.grad u) : D.total u = ‖Y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

theorem distance {Y Z : D.Hilbert} (hv : D.Test v) (hu : D.FiniteEnergy u)
    (ha : ⇑Y =ᵐ[D.μ] D.grad v) (hb : ⇑Z =ᵐ[D.μ] D.grad u) :
    D.total (v-u) = dist Y Z ^ 2 := by
  rw [dist_eq_norm]
  apply total_eq
  filter_upwards [Lp.coeFn_sub Y Z,ha,hb] with x he h h'
  rw [he,Pi.sub_apply,h,h',grad_sub (hv.smooth _) (hu.smooth _)]

theorem small {Z : D.Hilbert} (hu : D.FiniteEnergy u) (hz : Z ∈ D.exactSpace)
    (he : ⇑Z =ᵐ[D.μ] D.grad u) {ε : ℝ} (hε : 0 < ε) :
    ∃ v,D.Test v ∧ D.total (v-u) < ε := by
  obtain ⟨Y,⟨v,hv,ha⟩,h⟩ := Metric.mem_closure_iff.mp
    (show Z ∈ closure (D.tests : Set D.Hilbert) from hz) _ (Real.sqrt_pos.mpr hε)
  refine ⟨v,hv,?_⟩
  rw [distance hv hu ha he,dist_comm]
  exact (pow_lt_pow_left₀ h dist_nonneg (by decide : (2:ℕ) ≠ 0)).trans_eq (Real.sq_sqrt hε.le)

end Controlled

end Surface

end ANNS.ChapterIII.Uniformization
