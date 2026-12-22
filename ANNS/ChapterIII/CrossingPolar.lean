module

public import ANNS.ChapterIII.LogSectionPotentials
public import ANNS.ChapterIII.ComplexSpacePeak
public import ANNS.ChapterIII.NodeBranchIdeals

/-! # ANNS III.2.94. On the reduced crossing, the logarithm of the square norm has exactly one pole. -/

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

namespace Crossing

open Node NodeBranches Plurisubharmonic.Poles

def components (i : Fin 2) : Sections J.object.space ⊤ := J.restriction ⊤ (Node.coord i)

theorem components_value (x : J.object.space) (i : Fin 2) :
    atPointValue J.object x (components i) = (x.val : H 2) i :=
  (J.value_restrict (U := ⊤) ⟨x,trivial⟩ (Node.coord i)).trans
    (Atlas.value (A := Node.A) (W := ⊤) (Node.coord i) ⟨x.val,trivial⟩)

def logNorm := logSections J.object components

theorem log_psh : PshOn (base space) logNorm univ :=
  mini_exercise_2_89 space components

theorem only_pole (x : J.object.space) : logNorm x = ⊥ ↔ x = origin := by
  rw [logNorm,logSections_pole]
  exact ⟨fun h ↦ Subtype.ext (funext fun i ↦ (components_value x i).symm.trans (h i)),
    fun h ↦ by subst x; exact components_value origin⟩

theorem log_formula {x : J.object.space} (hx : x ≠ origin) :
    logNorm x = (Real.log (‖(x.val : H 2) 0‖^2 + ‖(x.val : H 2) 1‖^2) : WithBot ℝ) := by
  have hn : ∃ i, atPointValue J.object x (components i) ≠ 0 :=
    not_forall.mp fun h ↦ hx ((only_pole x).mp (logSections_pole.mpr h))
  rw [logNorm,logSections_eval hn,Fin.sum_univ_two,components_value,components_value]

def jump (x : J.object.space) : WithBot ℝ := if (x.val : H 2) 1 = 0 then 0 else 1

theorem jump_range (x : J.object.space) : jump x = 0 ∨ jump x = 1 := by
  unfold jump
  split <;> simp

theorem jump_bounded (x : J.object.space) : 0 ≤ jump x ∧ jump x ≤ 1 := by
  rcases jump_range x with h|h <;> simp [h]

end Crossing

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
