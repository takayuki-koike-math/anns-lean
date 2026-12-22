module

public import ANNSUedaBridge.SteinIntersections

/-! # ANNS IV.1.38. Shrinking an equation inside a fixed coordinate polydisc. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Oka.Stein
open Oka.AnalyticSheaf (in_coordinates holNear_of_open chart_inverse_tendsto)
namespace Shrinking
variable {p : X}

def delta (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem delta_pos (n : ℕ) : 0 < delta n := by unfold delta; positivity

theorem delta_strict : StrictAnti delta :=
  pow_right_strictAnti₀ (by norm_num) (by norm_num)

theorem delta_zero : Tendsto delta atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- A single chart and a single holomorphic equation, with a compact
closed polydisc in the chart. -/
structure Tube (C : Set X) where
  p : X
  R : ℝ
  pos : 0 < R
  carrier : Set X
  compact : IsCompact carrier
  source : carrier ⊆ (chartAt (ℂ × ℂ) p).source
  room : ∀ x ∈ carrier, ‖chartAt (ℂ × ℂ) p x - chartAt (ℂ × ℂ) p p‖ < R → x ∈ interior carrier
  f : X → ℂ
  hol : ∀ x ∈ carrier,ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f x
  zeros : ∀ x ∈ carrier,f x = 0 ↔ x ∈ C

namespace Tube
variable (T : Tube C)

def radius (n : ℕ) : ℝ := T.R / 2 + T.R / 2 * delta n

theorem radius_lt (n : ℕ) : T.R / 2 < T.radius n :=
  lt_add_of_pos_right _ (mul_pos (half_pos T.pos) (delta_pos n))

theorem radius_strict : StrictAnti T.radius :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left (delta_strict h) (half_pos T.pos)) _

theorem radius_le (n : ℕ) : T.radius n ≤ T.R := by
  have h := T.radius_strict.antitone (Nat.zero_le n)
  simpa only [show T.radius 0 = T.R from by simp [radius,delta]] using h

def shift (x : X) := chartAt (ℂ × ℂ) T.p x - chartAt (ℂ × ℂ) T.p T.p

theorem hol_shift [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] (h : x ∈ T.carrier) :
    ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ T.shift x := by
  have ho := (chartAt (ℂ × ℂ) T.p).open_source.mem_nhds (T.source h)
  exact ((show ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (chartAt (ℂ × ℂ) T.p)
    (chartAt (ℂ × ℂ) T.p).source from contMDiffOn_chart).contMDiffAt ho).sub contMDiffAt_const

end Tube
end Shrinking

end
end ANNS.ChapterIV.JetTopology
