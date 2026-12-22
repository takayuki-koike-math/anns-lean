module

public import ANNS.ChapterIII.ComplexCurveAction

/-! # ANNS III.2.178. Local inverse and holomorphicity of the orbit parametrization -/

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

variable [T2Space X]

theorem orbit_local (x : X) {z w : ℂ} (h : ‖w-z‖ < S.r) :
    S.orbit x w = S.move (w-z) (S.orbit x z) := by
  rw [← S.flow_of_lt h]
  exact congrArg (S.orbit x) (sub_add_cancel w z).symm |>.trans (S.orbit_add x _ _)

omit [T2Space X] in
theorem near (z : ℂ) : ∀ᶠ w in 𝓝 z, ‖w-z‖ < S.r := by
  filter_upwards [ball_mem_nhds z S.pos] with w hw
  exact dist_eq_norm w z ▸ (mem_ball.mp hw)

theorem orbit_regular (x : X) : line.Regular A (S.orbit x) := by
  intro z
  have h : line.RegularAt line (fun w => w-z) z :=
    line_iff.mpr (line_good.mpr (analyticAt_id.sub analyticAt_const))
  apply ((S.move_regular (S.orbit x z) (by simpa using S.pos : ‖z-z‖ < S.r)).comp (F:=fun w => w-z) h).congr
  filter_upwards [S.near z] with w hw
  exact (S.orbit_local x hw).symm

theorem orbit_continuous (x : X) : Continuous (S.orbit x) :=
  continuous_iff_continuousAt.mpr fun z => (S.orbit_regular x z).1

def sectionAt (x : X) (z : ℂ) (y : X) :=
  let u := S.u (S.orbit x z)
  u.c y - u.c (S.orbit x z) + z

omit [T2Space X] in
@[simp] theorem section_center (x : X) (z : ℂ) :
    S.sectionAt x z (S.orbit x z) = z := by simp [sectionAt]

omit [T2Space X] in
theorem section_regular (x : X) (z : ℂ) :
    A.RegularAt line (S.sectionAt x z) (S.orbit x z) := by
  let u := S.u (S.orbit x z)
  have h : line.RegularAt line (fun w => w - u.c (S.orbit x z) + z) (u.c (S.orbit x z)) :=
    line_iff.mpr (line_good.mpr ((analyticAt_id.sub analyticAt_const).add analyticAt_const))
  exact h.comp (line_iff.mpr (u.good (S.center _)))

theorem section_right (x : X) (z : ℂ) :
    ∀ᶠ y in 𝓝 (S.orbit x z), S.orbit x (S.sectionAt x z y) = y := by
  have h : Tendsto (S.sectionAt x z) (𝓝 (S.orbit x z)) (𝓝 z) := by
    simpa only [ContinuousAt,section_center] using (S.section_regular x z).1
  filter_upwards [h.eventually (S.near z),
      (S.u (S.orbit x z)).c.open_source.mem_nhds (S.center _)] with y hy hy'
  rw [S.orbit_local x hy]
  simp only [move,sectionAt,add_sub_cancel_right,add_sub_cancel,
    (S.u (S.orbit x z)).c.left_inv hy']

end System

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
