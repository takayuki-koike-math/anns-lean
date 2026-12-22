module

public import ANNS.ChapterIII.UniformCurvePrimitives

/-! # ANNS III.2.178. The local translation at every base point has the same expression in any overlapping chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation

variable {A : Atlas X} {b : A.Pure 1} (e : (Tangent.canonical b).data.Frame ⊤)

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open ANNS.ChapterIII.Hypersurface (plane)
open Function
variable {i j x : X} {f : X → ℂ} {z : ℂ}


open Metric

namespace System

variable {e} (S : System e) {w a : ℂ}

def move (z : ℂ) (x : X) : X := (S.u x).c.symm ((S.u x).c x + z)

theorem move_zero (x : X) : S.move 0 x = x := by
  rw [move,add_zero,(S.u x).c.left_inv (S.center x)]

theorem inside (x : X) (hz : ‖z‖ < S.r) : (S.u x).c x + z ∈ (S.u x).c.target := by
  apply S.lifts x
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
  exact hz

theorem move_regular (x : X) (hz : ‖z‖ < S.r) :
    line.RegularAt A (fun w => S.move w x) z := by
  have h : line.RegularAt line (fun w => (S.u x).c x + w) z :=
    line_iff.mpr (line_good.mpr (analyticAt_const.add analyticAt_id))
  exact ((S.u x).inverse_regular (S.inside x hz)).comp h

theorem move_cont (x : X) (hz : ‖z‖ < S.r) : ContinuousAt (fun w => S.move w x) z :=
  (S.move_regular x hz).1

theorem move_inj (x : X) (hz : ‖z‖ < S.r) (hw : ‖w‖ < S.r)
    (he : S.move z x = S.move w x) : z = w := by
  apply add_left_cancel (a := (S.u x).c x)
  exact (S.u x).c.symm.injOn (S.inside x hz) (S.inside x hw) he

theorem translated (x : X) (hz : ‖z‖ < S.r) (v : Primitive e)
    (hv : S.move z x ∈ v.c.source) :
    ∀ᶠ t in 𝓝 z,S.move t x ∈ v.c.source ∧
      v.c (S.move t x) = v.c (S.move z x) + (t-z) := by
  have hc := S.move_cont x hz
  have hm := (S.u x).difference v ((S.u x).c.map_target (S.inside x hz)) hv
  have h (s : ℂ) (hs : ‖s‖ < S.r) : (S.u x).c (S.move s x) = (S.u x).c x + s :=
    (S.u x).c.right_inv (S.inside x hs)
  filter_upwards [hc.eventually hm,hc.eventually (v.c.open_source.eventually_mem hv),
    continuousAt_id.norm.eventually (gt_mem_nhds hz)] with t ht hu hw
  refine ⟨hu,?_⟩
  change (S.u x).c (S.move t x) - v.c (S.move t x) =
    (S.u x).c (S.move z x) - v.c (S.move z x) at ht
  rw [h t hw,h z hz] at ht
  linear_combination -ht

end System

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
