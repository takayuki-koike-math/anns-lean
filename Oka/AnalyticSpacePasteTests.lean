module

public import Oka.AnalyticSpacePasteChange

/-! Injection, surjection and isomorphism for a pasted comparison are exactly the corresponding tests for the first comparison after the second base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable (s : IsPullback j g f k) (t : IsPullback a b g i)
variable (q : ℕ) (M : SheafOfModules.{0} X.R)

theorem horizontal_mono :
    Mono (change (t.paste_horiz s) q M) ↔ Mono (changeOf (change s q M) t) := by
  rw [← mono_comp_iff_of_mono _ ((image b q).map (pullCompose j a M).hom),
    horizontal_change s t,mono_comp_iff_of_isIso]

theorem horizontal_epi :
    Epi (change (t.paste_horiz s) q M) ↔ Epi (changeOf (change s q M) t) := by
  rw [← epi_comp_iff_of_isIso _ ((image b q).map (pullCompose j a M).hom),
    horizontal_change s t,epi_comp_iff_of_epi]

theorem horizontal_iso :
    IsIso (change (t.paste_horiz s) q M) ↔ IsIso (changeOf (change s q M) t) := by
  rw [← isIso_comp_right_iff _ ((image b q).map (pullCompose j a M).hom),
    horizontal_change s t,isIso_comp_left_iff]
end BaseChange
end Oka.Grauert.AnalyticSpace
