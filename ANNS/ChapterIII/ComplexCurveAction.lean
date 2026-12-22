module

public import ANNS.ChapterIII.DyadicCurveFlow

/-! # ANNS III.2.178. An additive action of the complex plane by subdividing complex times -/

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

def flow (z : ℂ) : X → X := S.iterateAt z (S.small_eventually z).exists.choose

variable [T2Space X]

theorem flow_eq {n : ℕ} (h : ‖small z n‖ < S.r) : S.flow z = S.iterateAt z n := by
  let m' := (S.small_eventually z).exists.choose
  exact (S.stable z (S.small_eventually z).exists.choose_spec (max m' n)
    (le_max_left _ _)).symm.trans (S.stable z h _ (le_max_right _ _))

theorem flow_of_lt (h : ‖z‖ < S.r) : S.flow z = S.move z := by
  rw [S.flow_eq (n:=0) (by simpa [small] using h)]
  simp [iterateAt,small]

theorem flow_zero : S.flow 0 = id := by
  rw [S.flow_of_lt (by simpa using S.pos)]
  exact funext S.move_zero

theorem flow_add (z w : ℂ) : S.flow (z+w) = S.flow z ∘ S.flow w := by
  obtain ⟨n,hz,hw,hs⟩ := ((S.small_eventually z).and
    ((S.small_eventually w).and (S.small_eventually (z+w)))).exists
  rw [S.flow_eq hs,S.flow_eq hz,S.flow_eq hw,iterateAt,iterateAt,iterateAt]
  have hsum : small (z+w) n = small z n + small w n := add_mul _ _ _
  rw [hsum] at hs ⊢
  have hc : Function.Commute (S.move (small z n)) (S.move (small w n)) := by
    have hr := S.local_add hw hz (by rw [add_comm]; exact hs)
    rw [add_comm] at hr
    exact fun x => congrFun ((S.local_add hz hw hs).symm.trans hr) x
  rw [S.local_add hz hw hs,hc.comp_iterate]

def orbit (x : X) (z : ℂ) : X := S.flow z x

@[simp] theorem orbit_zero (x : X) : S.orbit x 0 = x :=
  congrFun S.flow_zero x

theorem orbit_add (x : X) (z w : ℂ) : S.orbit x (z+w) = S.orbit (S.orbit x w) z :=
  congrFun (S.flow_add z w) x

end System

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
