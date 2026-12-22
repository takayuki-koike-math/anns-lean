module

public import ANNS.ChapterIII.CurvePeriodGroup

/-! # ANNS III.2.178. Uniformization by a translation covering in the presence of a holomorphic frame -/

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

variable [T2Space X] [PreconnectedSpace X]

theorem periodic (x : X) : PeriodicCover (S.orbit x) where
  quotient := S.orbit_quotient x
  injective := by
    refine ⟨ball 0 S.r,ball_mem_nhds 0 S.pos,?_⟩
    intro z hz w hw he
    rw [mem_ball,dist_zero_right] at hz hw
    rw [orbit,orbit,S.flow_of_lt hz,S.flow_of_lt hw] at he
    exact S.move_inj x hz hw he
  translate := by
    intro z w he u
    rw [S.orbit_add,S.orbit_add x u w,he]

theorem covering (x : X) : IsCoveringMap (S.orbit x) :=
  (S.periodic x).cover.isCoveringMap

theorem uniformize (x : X) :
    Lift.LocalBiholo A (S.covering x).isLocalHomeomorph line :=
  S.local_biholo x _

end System

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
