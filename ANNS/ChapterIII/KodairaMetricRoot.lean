module

public import ANNS.ChapterIII.KodairaMetricPower

/-! # ANNS v1.2 pp.483–484. The root metric is unique and its m-th power recovers the given metric -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms

open ComplexTangent Atlas HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic Plurisubharmonic.Strict
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (K L : HolBundle.Object A 1) {x : X} {m n : ℕ}


variable [T2Space X] [ParacompactSpace X]

theorem ratio_root (h : L.data.Metric) (k : (Line.power L m).data.Metric) (y : X) :
    h.ψ (rootMetric L h k) y = (m:ℝ)⁻¹ * (powerMetric L h m).ψ k y := by
  obtain ⟨a,ha⟩ := L.data.displays_cover y
  rw [h.psi_apply _ a ha,rootMetric,Hodge.LineWeights.shift_weight h _ a ha,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left]

theorem power_root (h : L.data.Metric) (k : (Line.power L m).data.Metric) (hm : 0 < m) :
    powerMetric L (rootMetric L h k) m = k := by
  apply same_ratio (Line.power L m) (powerMetric L h m)
  intro y
  rw [ratio_power,ratio_root,mul_inv_cancel_left₀ (by positivity)]

theorem root_power (h g : L.data.Metric) (hm : 0 < m) :
    rootMetric L h (powerMetric L g m) = g := by
  apply same_ratio L h
  intro y
  rw [ratio_root,ratio_power,inv_mul_cancel_left₀ (by positivity)]

theorem root_unique (h g : L.data.Metric) (k : (Line.power L m).data.Metric)
    (hm : 0 < m) (he : powerMetric L g m = k) : g = rootMetric L h k := by
  rw [← he,root_power L h g hm]

theorem root_independent (h g : L.data.Metric) (k : (Line.power L m).data.Metric)
    (hm : 0 < m) : rootMetric L h k = rootMetric L g k :=
  root_unique L g _ k hm (power_root L h k hm)

/-- For m positive, tensor power is a bijection on smooth Hermitian metrics. -/
def equivalence (h : L.data.Metric) (hm : 0 < m) :
    L.data.Metric ≃ (Line.power L m).data.Metric where
  toFun g := powerMetric L g m
  invFun k := rootMetric L h k
  left_inv g := root_power L h g hm
  right_inv k := power_root L h k hm

end ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms
