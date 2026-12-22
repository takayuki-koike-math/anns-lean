module

public import ANNSUedaBridge.AmbientDiskCoherence

/-! # ANNS III.3.10. Admissible parameter radii inside a specified ambient plane domain. -/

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
def radii (f : ℂ → ℂ) (μ : ℂ) (U : Set ℂ) : Set ℝ≥0∞ :=
  {R | ∃ h, Chart f μ U h R}

def extent (f : ℂ → ℂ) (μ : ℂ) (U : Set ℂ) : ℝ≥0∞ := sSup (radii f μ U)

theorem Chart.le (w : Chart f μ U h R) : R ≤ extent f μ U :=
  le_sSup (s:=radii f μ U) ⟨h,w⟩

theorem Ambient.some (a : Ambient f μ U) (l : Linearizing f μ g) :
    ∃ r : ℝ, 0 < r ∧ Chart f μ U g (ENNReal.ofReal r) := by
  have t : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [l.zero] using l.analytic.continuousAt.tendsto
  obtain ⟨r,v,s⟩ := Metric.mem_nhds_iff.mp
    (l.analytic.eventually_analyticAt.and (t.eventually (a.isOpen.mem_nhds a.origin)))
  refine ⟨r,v,ENNReal.ofReal_pos.mpr v,l,?_,?_⟩
  · rw [eball_ofReal]
    exact fun _ h => (s h).1
  rw [eball_ofReal]
  exact fun _ h => (s h).2

theorem Ambient.positive (a : Ambient f μ U) (l : Linearizing f μ g) :
    0 < extent f μ U := by
  obtain ⟨_,_,h⟩ := a.some l
  exact h.pos.trans_le h.le
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
