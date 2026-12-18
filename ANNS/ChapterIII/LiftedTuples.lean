module

public import ANNS.ChapterIII.ClosedWindow
public import ANNS.ChapterIII.LocalSectionPull
public import ANNS.ChapterIII.SimultaneousLifts

/-! # ANNS III.2.34. Retaining the lifted classes, including nilpotent elements, after shrinking -/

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

namespace LocalCoordinates

open Atlas

variable {Ω : Opens (H n)} {Δ : Opens (H m)}

open LocalComparison

variable (J : DefiningIdeal R)

theorem along_window (j : V ≤ U) (a : Sections R.space U) (s : Sections J.object.space ⊤)
    (h : J.restriction U a = J.restrict (homOfLE le_top) s) :
    pull (inside J V) (ClosedChart.pull (LocRingSpC.inclusion R V)
      (U := U) (fun x ↦ j x.property) a) = pull (incl J V) s := by
  have hu : ∀ p : (source J V).space, J.inclusionMap.val.base ((incl J V).val.base p) ∈ U :=
    fun p ↦ j p.property
  refine (pull_local (inside J V) _ _ a).trans ?_
  refine (pull_congr _ _ (inside_comp J V) _ hu a).trans ?_
  refine (pull_app (incl J V) J.inclusionMap hu a).trans ?_
  change ClosedChart.pull (incl J V) (R := J.object) (U := J.pre U) hu (J.restriction U a) = _
  rw [h]
  exact pull_res (incl J V) (R := J.object) (U := J.pre U) hu s

theorem value_lift (a : Sections R.space U) (s : Sections J.object.space ⊤)
    (h : J.restriction U a = J.restrict (homOfLE le_top) s) (p : J.pre U) :
    R.value (U := U) ⟨p.val.val,p.property⟩ a =
      J.object.germValue p.val (globalGerm J.object p.val s) := by
  rw [← J.value_restrict p a,h]
  exact congrArg (J.object.germValue p.val)
    (J.object.space.presheaf.germ_res_apply (homOfLE (le_top : J.pre U ≤ ⊤)) p.val p.property s)

end LocalCoordinates

end ANNS.ChapterIII.ComplexGeometry
