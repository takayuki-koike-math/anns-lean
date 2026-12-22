module

public import ANNSUedaBridge.AmbientDiskAdmissible

/-! # ANNS III.3.10. The supremum itself is admissible. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace SiegelDisc
open Schroeder ANNS.ChapterIII.SmallCycles
open scoped ENNReal NNReal
variable {μ x y z : ℂ} {f g h k : ℂ → ℂ} {p q : Series} {U V : Set ℂ}
  {r s : ℝ} {R S : ℝ≥0∞} {n : ℕ}
theorem Ambient.le_radius (a : Ambient f μ U) (l : Linearizing f μ g)
    (t : HasFPowerSeriesAt g p 0) : extent f μ U ≤ p.radius := by
  apply sSup_le
  rintro _ ⟨_,w⟩
  exact (w.series a l t).r_le

theorem smaller_chart (v : z ∈ eball (0:ℂ) (extent f μ U)) :
    ∃ R h, Chart f μ U h R ∧ z ∈ eball (0:ℂ) R := by
  rw [mem_iff,extent,lt_sSup_iff] at v
  obtain ⟨R,⟨h,w⟩,u⟩ := v
  exact ⟨R,h,w,mem_iff.mpr u⟩

theorem Ambient.largest (a : Ambient f μ U) (l : Linearizing f μ g)
    (t : HasFPowerSeriesAt g p 0) : Chart f μ U p.sum (extent f μ U) := by
  obtain ⟨_,_,w⟩ := a.some l
  have b := (p.hasFPowerSeriesOnBall t.radius_pos).mono (a.positive l) (a.le_radius l t)
  refine ⟨a.positive l,(w.canonical a l t).linear,b.analyticOnNhd,?_⟩
  intro x hx
  obtain ⟨_,_,k,u⟩ := smaller_chart hx
  exact (k.canonical a l t).maps u
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
