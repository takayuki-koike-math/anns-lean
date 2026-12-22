module

public import ANNSUedaBridge.AmbientDiskCauchy

/-! # ANNS III.3.10. The ambient open set and a normalized linearizing map on a parameter disc. -/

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
/-- The open set in the dynamical plane is fixed before taking any maximum. -/
structure Ambient (f : ℂ → ℂ) (μ : ℂ) (U : Set ℂ) : Prop where
  isOpen : IsOpen U
  origin : (0:ℂ) ∈ U
  hol : AnalyticOnNhd ℂ f U
  zero : f 0 = 0
  first : deriv f 0 = μ
  unit : ‖μ‖ = 1
  irrational : Aperiodic μ

/-- No injectivity or global conjugacy is assumed. Both follow on this disc. -/
structure Chart (f : ℂ → ℂ) (μ : ℂ) (U : Set ℂ) (h : ℂ → ℂ) (R : ℝ≥0∞) : Prop where
  pos : 0 < R
  linear : Linearizing f μ h
  hol : AnalyticOnNhd ℂ h (eball 0 R)
  maps : MapsTo h (eball 0 R) U

theorem Chart.shrink (w : Chart f μ U h R) (v : 0 < S) (l : S ≤ R) : Chart f μ U h S :=
  ⟨v,w.linear,w.hol.mono (eball_subset_eball l),w.maps.mono_left (eball_subset_eball l)⟩

theorem Ambient.nonresonant (a : Ambient f μ U) : Nonresonant μ :=
  nonresonant_of_unit a.unit a.irrational

theorem Ambient.rotate (a : Ambient f μ U) (h : z ∈ eball (0:ℂ) R) :
    μ * z ∈ eball (0:ℂ) R := mul_mem a.unit.le h
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
