module

public import ANNS.ChapterIII.PicardContinuousAtlas

/-! # ANNS III.2.137. Evaluated scalar cocycles versus the actual bundle charts of III.2.58 -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Picard
open ANNS.LineClass (Exp period period_ne)
open Function
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
set_option maxHeartbeats 1800000

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
open Potentials.FlatLines (hol UnitSec toUnit ScalarGerms scalar_section scalar_ext)
set_option synthInstance.maxHeartbeats 260000

open Descent
open Potentials.FlatLines (comparison)
variable (h : IsComplexSpace R)

open SpaceBundle RankDescent
open scoped ContinuousAtlas ANNS.CousinData.Vector

namespace ReducedLine
variable (P Q : Object R 1)

abbrev continuousLine := presentation h P.A.frames.line.atlas

theorem chart_value (i j : P.A.I) (p : R.space) (hi : p ∈ P.A.U i) (hj : p ∈ P.A.U j) :
    ((continuousLine h P).atlas.cocycle.transition i j p : ℂ) =
      (P.charts.cocycle.transition i j p).val 0 0 := by
  refine (transition h P.A.frames.line.atlas i j p hi hj).trans ?_
  rw [Cocycle.line_transition,P.coord i j p hi hj]
  let y : ↥(P.A.U i ⊓ P.A.U j) := ⟨p,hi,hj⟩
  exact congrArg (fun u : LinearGroup 1 => u.val 0 0)
    (eval_g P.A i j inf_le_left inf_le_right y)

variable (hr : Reduced R)

theorem forget_bundle :
    forget h (lines h hr (SpaceBundle.bundleClass h hr P)) =
      ContinuousAtlas.bundleClass (X:=R.space.toTopCat) (continuousLine h P) :=
  presentation_eq h _ (lineCech_apply h hr P)

theorem c1_eq_iff_isomorphic :
    c1 h (lines h hr (SpaceBundle.bundleClass h hr P)) =
        c1 h (lines h hr (SpaceBundle.bundleClass h hr Q)) ↔
      (continuousLine h P).atlas.Isomorphic (continuousLine h Q).atlas := by
  rw [c1_eq_iff,forget_bundle,forget_bundle]
  exact Quotient.eq

theorem trivial_iff :
    lines h hr (SpaceBundle.bundleClass h hr P) ∈ Pic0 h ↔
      ContinuousAtlas.bundleClass (X:=R.space.toTopCat) (continuousLine h P) = 0 := by
  rw [mem_iff,forget_bundle]
end ReducedLine

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
