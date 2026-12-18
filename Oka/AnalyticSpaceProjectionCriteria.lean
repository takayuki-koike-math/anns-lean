module

public import Oka.AnalyticSpaceProjectionTransform

/-! Testing the projection morphism by a finite analytic base change in arbitrary degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor BaseChange ProperImage


namespace Projection
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable (M : SheafOfModules.{0} X.R) (q : ℕ)

variable (h : IsProperMap k.base) (e : FiniteOver k.base)
include h e

theorem change_mono : Mono (arrow f (directStructure k) M q) ↔ Mono (change sq q M) := by
  let _ := target_iso sq M q h e
  let _ := multiply_iso k ((image f q).obj M) e
  rw [← mono_comp_iff_of_mono _ (target sq M q),square,mono_comp_iff_of_isIso]
  exact FibreStalk.push_mono k.lift.σ Y.scalars Z.scalars (RingHom.ext k.constants) e _

theorem change_epi : Epi (arrow f (directStructure k) M q) ↔ Epi (change sq q M) := by
  let _ := target_iso sq M q h e
  let _ := multiply_iso k ((image f q).obj M) e
  rw [← epi_comp_iff_of_isIso _ (target sq M q),square,epi_comp_iff_of_epi]
  exact FibreStalk.push_epi k.lift.σ Y.scalars Z.scalars (RingHom.ext k.constants) e _

theorem change_iso : IsIso (arrow f (directStructure k) M q) ↔ IsIso (change sq q M) := by
  let _ := target_iso sq M q h e
  let _ := multiply_iso k ((image f q).obj M) e
  rw [← isIso_comp_right_iff _ (target sq M q),square,isIso_comp_left_iff]
  exact FibreStalk.push_iso k.lift.σ Y.scalars Z.scalars (RingHom.ext k.constants) e _
end Projection
end Oka.Grauert.AnalyticSpace
