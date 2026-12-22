module

public import ANNSUedaBridge.ExternalSiegel
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # ANNS III.3.11. Inversion at infinity for the inverse exterior map. -/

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
namespace CircleKAM
open Complex
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

/-- Extending the conjugate by reciprocal coordinates across infinity. -/
def inverseChart (h : OpenPartialHomeomorph ℂ ℂ) (z : ℂ) :=
  if z = 0 then 0 else (h.symm z⁻¹)⁻¹

theorem inverseChart_zero (h : OpenPartialHomeomorph ℂ ℂ) : inverseChart h 0 = 0 :=
  ite_eq_left rfl

theorem inverseChart_limit (hh : Perez.Exterior K h) :
    ContinuousAt (inverseChart h) 0 := by
  rw [continuousAt_iff_punctured_nhds,inverseChart_zero]
  apply (tendsto_inv₀_cobounded.comp (hh.inverse_infinity.comp
    (tendsto_inv₀_nhdsNE_zero (α:=ℂ)))).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (ite_eq_right (show z ≠ 0 from hz) : inverseChart h z = _).symm

theorem inv_out (p : 0 < δ) (s : K ⊆ closedBall 0 δ)
    (hz : z ∈ ball 0 δ⁻¹) (j : z ≠ 0) : z⁻¹ ∉ K := by
  have w := mem_ball_zero_iff.mp hz
  intro a
  have b := mem_closedBall_zero_iff.mp (s a)
  rw [norm_inv] at b
  exact w.not_ge ((inv_le_comm₀ (norm_pos_iff.mpr j) p).mp b)

theorem inverseChart_analytic (hh : Perez.ExteriorHolomorphic K h)
    (a : z⁻¹ ∉ K) (j : z ≠ 0) : AnalyticAt ℂ (inverseChart h) z := by
  have b := hh.inverse z⁻¹ (by rwa [hh.target])
  have t : h.symm z⁻¹ ≠ 0 := norm_ne_zero_iff.mp
    (zero_lt_one.trans (hh.toExterior.inverse_outside a)).ne'
  have u : AnalyticAt ℂ (fun w => (h.symm w⁻¹)⁻¹) z :=
    (b.comp (f:=fun x => x⁻¹) (analyticAt_id.inv j)).inv t
  apply u.congr
  filter_upwards [isOpen_ne.mem_nhds j] with w hw
  exact (ite_eq_right hw : inverseChart h w = _).symm

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
