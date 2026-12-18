module

public import Oka.AnalyticSpacePureFull
public import Oka.AnalyticSpacePasteUnit
public import Oka.AnalyticSpaceBaseDetectEpi

/-! Any surjective analytic map reflects epimorphisms onto finite type sheaves. A split adjunction unit on such a target is automatically invertible. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace BaseChange
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y}
variable {M N : SheafOfModules.{0} Y.R} (h : IsProperMap f.base)

theorem pullCompose_natural (j : W ⟶ X) (v : M ⟶ N) :
    (pull (j ≫ f)).map v ≫ (pullCompose f j N).hom =
      (pullCompose f j M).hom ≫ (pull j).map ((pull f).map v) :=
  ((Ringed.adjunction (j ≫ f).lift.σ).leftAdjointUniq
    ((Ringed.adjunction f.lift.σ).comp (Ringed.adjunction j.lift.σ))).hom.naturality v

theorem pull_comp_epi (j : W ⟶ X) (v : M ⟶ N) :
    Epi ((pull (j ≫ f)).map v) ↔ Epi ((pull j).map ((pull f).map v)) := by
  rw [← epi_comp_iff_of_isIso _ (pullCompose f j N).hom,pullCompose_natural,epi_comp_iff_of_epi]

theorem reflect_epi (t : Function.Surjective f.base) (v : M ⟶ N) (n : N.IsFiniteType)
    (e : Epi ((pull f).map v)) : Epi v := by
  apply (epi_iff_points v n).mpr
  intro y
  obtain ⟨x,rfl⟩ := t y
  rw [← show pointIn x ≫ f = pointIn (X := Y) (f.base x) from reduced_ext fun _ => rfl]
  exact (pull_comp_epi (pointIn x) v).mpr inferInstance

theorem pull_retract (r : push f.lift.σ ((pull f).obj M) ⟶ M)
    (e : r ≫ Ringed.unit f.lift.σ M = 𝟙 _) :
    (pull f).map (Ringed.unit f.lift.σ M ≫ r) = 𝟙 _ := by
  apply Ringed.unique f.lift.σ
  rw [Ringed.unit_natural,Category.assoc,e,Category.comp_id,
    CategoryTheory.Functor.map_id,Category.comp_id]

theorem UnitSplits.iso_of_onto (b : UnitSplits f M) (t : Function.Surjective f.base)
    (m : M.IsFiniteType) : IsIso (Ringed.unit f.lift.σ M) := by
  obtain ⟨r,e⟩ := b
  have u : Epi ((pull f).map (Ringed.unit f.lift.σ M ≫ r)) := by
    rw [pull_retract r e]
    infer_instance
  have v := reflect_epi t _ m u
  have : Epi r := epi_of_epi (Ringed.unit f.lift.σ M) r
  exact ⟨r,(cancel_epi r).mp (by rw [← Category.assoc,e,Category.id_comp,Category.comp_id]),e⟩
end BaseChange
end Oka.Grauert.AnalyticSpace
