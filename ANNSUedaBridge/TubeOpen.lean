module

public import ANNSUedaBridge.TubeChart

/-! # ANNS IV.1.38. Cofinal patches with a fixed core on the curve. -/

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

namespace Tube
variable (T : Tube C)

variable [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]

def patch (n : ℕ) : Opens X := by
  refine ⟨{x | x ∈ T.carrier ∧ ‖T.shift x‖ < T.radius n ∧ ‖T.f x‖ < delta n},?_⟩
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨h,hx,hf⟩
  have hm := mem_interior_iff_mem_nhds.mp (T.room x h (hx.trans_le (T.radius_le n)))
  have hi := (T.hol_shift h).continuousAt.norm.eventually (gt_mem_nhds hx)
  have hj := (T.hol x h).continuousAt.norm.eventually (gt_mem_nhds hf)
  exact inter_mem hm (inter_mem hi hj)

theorem mem (n : ℕ) : x ∈ T.patch n ↔
    x ∈ T.carrier ∧ ‖T.shift x‖ < T.radius n ∧ ‖T.f x‖ < delta n := Iff.rfl

theorem subset (n : ℕ) : (T.patch n : Set X) ⊆ T.carrier := fun _ h => (T.mem n).mp h |>.1

theorem core (hx : x ∈ C) (h : x ∈ T.carrier) (hs : ‖T.shift x‖ < T.R / 2)
    (n : ℕ) : x ∈ T.patch n :=
  (T.mem n).mpr ⟨h,hs.trans (T.radius_lt n),by rw [(T.zeros x h).mpr hx,norm_zero];exact delta_pos n⟩

theorem anchor : IsOpen {x | x ∈ T.carrier ∧ ‖T.shift x‖ < T.R / 2} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨h,hx⟩
  have hm := mem_interior_iff_mem_nhds.mp (T.room x h (hx.trans (half_lt_self T.pos)))
  exact inter_mem hm ((T.hol_shift h).continuousAt.norm.eventually (gt_mem_nhds hx))

end Tube
end Shrinking

end
end ANNS.ChapterIV.JetTopology
