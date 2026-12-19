module

public import ANNS.ChapterIII.SteinHull
public import ANNS.ChapterIII.ContinuousSectionValues

/-! # ANNS III.2.157. Comparison with the supremum formula on every compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 762000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}

/-- The function in the supremum in III.2.157, on the original space. -/
def normValue (s : Sections R.space ⊤) (x : R.space) : ℝ :=
  ‖R.value (U := ⊤) ⟨x,trivial⟩ s‖

theorem continuous_normValue (h : IsComplexSpace R) (s : Sections R.space ⊤) :
    Continuous (normValue (R := R) s) :=
  (ReducedFunctions.continuous_value (U := ⊤) h s).norm.comp
    (continuous_id.subtype_mk fun _ ↦ trivial)

/-- At the empty compact set the constant one makes the right hand side false. -/
theorem mem_hull_iff_sup (h : IsComplexSpace R) (k : IsCompact K) (x : R.space) :
    x ∈ HolomorphicHull R K ↔ ∀ s : Sections R.space ⊤,
      normValue (R := R) s x ≤ sSup (normValue (R := R) s '' K) := by
  constructor
  · intro u s
    apply u s _
    intro z hz
    exact le_csSup (k.bddAbove_image (continuous_normValue h s).continuousOn)
      (Set.mem_image_of_mem _ hz)
  intro u s r b
  rcases Set.eq_empty_or_nonempty K with e|a
  · subst K
    have m := u 1
    simp [normValue,Real.sSup_empty] at m
    exact (not_le_of_gt zero_lt_one m).elim
  exact (u s).trans (csSup_le (a.image _) (by
    rintro _ ⟨z,hz,rfl⟩
    exact b z hz))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

