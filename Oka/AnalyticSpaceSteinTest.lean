module

public import Oka.AnalyticSpaceSteinCancelFinite

/-! The natural map of Stein factors is an isomorphism exactly when the original structure sheaf commutes with base change in degree zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SteinChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {P P' : AnalyticSpace} {q : X ⟶ P} {d : P ⟶ Y}
variable {r : P' ⟶ P} {b : P' ⟶ Z}
variable (h : IsSteinFactorization f q d) (t : IsPullback r b d k)
variable {T : AnalyticSpace} {p : W ⟶ T} {l : T ⟶ Z}
variable (u : IsSteinFactorization g p l)

open BaseChange

theorem unit_mono (p : W ⟶ T) (c : T ⟶ P') (a : SteinProjection p) :
    Mono (Evaluated.unitMap (p ≫ c).lift.σ) ↔ Mono (Evaluated.unitMap c.lift.σ) := by
  have b := Evaluated.unit_iso a.structure_iso
  exact mono_comp_iff_of_mono (Evaluated.unitMap c.lift.σ)
    ((direct c.lift.σ).map (Evaluated.unitMap p.lift.σ))

theorem unit_epi (p : W ⟶ T) (c : T ⟶ P') (a : SteinProjection p) :
    Epi (Evaluated.unitMap (p ≫ c).lift.σ) ↔ Epi (Evaluated.unitMap c.lift.σ) := by
  have b := Evaluated.unit_iso a.structure_iso
  exact epi_comp_iff_of_isIso (Evaluated.unitMap c.lift.σ)
    ((direct c.lift.σ).map (Evaluated.unitMap p.lift.σ))

theorem unit_iso (p : W ⟶ T) (c : T ⟶ P') (a : SteinProjection p) :
    IsIso (Evaluated.unitMap (p ≫ c).lift.σ) ↔ IsIso (Evaluated.unitMap c.lift.σ) := by
  have b := Evaluated.unit_iso a.structure_iso
  exact isIso_comp_right_iff (Evaluated.unitMap c.lift.σ)
    ((direct c.lift.σ).map (Evaluated.unitMap p.lift.σ))

theorem comparison_mono :
    Mono (Evaluated.unitMap (comparison sq h t u).lift.σ) ↔
      Mono (change sq 0 (SheafOfModules.unit X.R)) := by
  rw [first_mono sq h t,← triangle sq h t u,unit_mono p _ u.projection]

theorem comparison_epi :
    Epi (Evaluated.unitMap (comparison sq h t u).lift.σ) ↔
      Epi (change sq 0 (SheafOfModules.unit X.R)) := by
  rw [first_epi sq h t,← triangle sq h t u,unit_epi p _ u.projection]

theorem comparison_iso :
    IsIso (Evaluated.unitMap (comparison sq h t u).lift.σ) ↔
      IsIso (change sq 0 (SheafOfModules.unit X.R)) := by
  rw [first_iso sq h t,← triangle sq h t u,unit_iso p _ u.projection]

theorem criterion : IsIso (comparison sq h t u) ↔
    IsIso (change sq 0 (SheafOfModules.unit X.R)) := by
  rw [iso_iff,first_iso sq h t]
  exact ⟨fun e => Evaluated.unit_iso e.structure_iso,
    fun _ => SteinProjection.iff_unit.mpr
      ⟨proper sq h t,⟨asIso (Evaluated.unitMap (first sq h t).lift.σ)⟩⟩⟩
end SteinChange
end Oka.Grauert.AnalyticSpace
