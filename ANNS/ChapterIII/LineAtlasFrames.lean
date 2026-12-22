module

public import ANNS.ChapterIII.UnitaryTransitionScalar

/-! # ANNS III.2.130. Recover the original scalar transition units inside rank-one module frames -/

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

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

namespace FlatLines
open Plurisubharmonic.Poles
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
open scoped Classical
set_option synthInstance.maxHeartbeats 260000

variable {ι : Type} {O : ι → Opens R.space} {c : Comparison.A (loc R) O 1}
    {b : Comparison.A (hol R) O 0}

open SpaceBundle RankDescent
variable {M N : Modules.Mod R.space.toRingedSpace}

variable (B : Descent.Atlas R.space.toRingedSpace)

def frames (R : LocRingSpC) (B : Descent.Atlas R.space.toRingedSpace) :
    Frames B.moduleSheaf 1 where
  I := B.I
  U := B.U
  cover := B.total
  e i := {
    coord := fun h ↦ (B.chart i h).trans (RankDescent.singleton _).symm
    res := fun h k x _ ↦ B.chart_natural i h k x }

theorem frames_value (i j : B.I) :
    ((frames R B).transition.matrix i j).val 0 0 = B.g i j inf_le_left inf_le_right := by
  exact (((frames R B).e i).line_change ((frames R B).e j) inf_le_left inf_le_right).symm.trans
    (B.coeff_g i j inf_le_left inf_le_right)

theorem transport_flat (f : M ≅ N) (u : Flat.Structure R N 1) :
    Flat.definition_2_123 R M 1 := by
  refine ⟨u.positive,u.frames.transport f,fun i j ↦ ?_⟩
  have he : ((u.frames.transport f).transition.matrix i j) = u.frames.transition.matrix i j :=
    (u.frames.e i).transport_change (u.frames.e j) f inf_le_left inf_le_right
  rw [he]
  exact u.compatible i j

theorem frames_transition (u : Frames M 1) (i j : u.I)
    (hi : W ≤ u.U i) (hj : W ≤ u.U j) :
    (toUnit R (edge (hol R).obj u.U u.line.a i j hi hj)).val =
      (u.transition.g i j hi hj).val 0 0 := by
  exact (congrArg (fun z ↦ (toUnit R z).val) (u.line.edge_a i j hi hj)).trans
    (((u.e i).line_change (u.e j) hi hj).trans
      (congrArg (fun v : Mat R 1 W ↦ v.val 0 0) (u.transition_g i j hi hj).symm))

end FlatLines

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
