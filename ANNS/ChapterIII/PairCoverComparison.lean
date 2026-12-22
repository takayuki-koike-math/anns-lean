module

public import ANNS.ChapterIII.PairLocalImmersion

/-! # ANNS III.2.71–72. Recovering a space from a two-open cover and its overlap -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open

namespace Union

variable {i : C ⟶ T} {j : C ⟶ S} (Y : Union i j)
    (a : T ⟶ R) (b : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion a.val]
    [LocallyRingedSpace.IsOpenImmersion b.val]

theorem compare_injective (p : Y.total ⟶ R) (hl : Y.left ≫ p = a) (hr : Y.right ≫ p = b)
    (ho : ∀ x : T.space, b.val.base ⁻¹' {a.val.base x} ⊆
      j.val.base '' (i.val.base ⁻¹' {x})) :
    Function.Injective p.val.base := by
  have h (x : T.space) (y : S.space)
      (he : p.val.base (Y.left.val.base x) = p.val.base (Y.right.val.base y)) :
      Y.left.val.base x = Y.right.val.base y := by
    rw [map_comp _ _ hl,map_comp _ _ hr] at he
    obtain ⟨z,hz,ez⟩ := ho x (show y ∈ b.val.base ⁻¹' {a.val.base x} from he.symm)
    change i.val.base z = x at hz
    rw [← hz,← ez]
    exact congrArg (fun k : C ⟶ Y.total => k.val.base z) Y.condition
  intro x y e
  rcases Y.cover x with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
    rcases Y.cover y with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · rw [map_comp _ _ hl,map_comp _ _ hl] at e
    rw [(embedding a).injective e]
  · exact h x y e
  · exact (h y x e.symm).symm
  · rw [map_comp _ _ hr,map_comp _ _ hr] at e
    rw [(embedding b).injective e]

theorem compare (p : Y.total ⟶ R) (hl : Y.left ≫ p = a) (hr : Y.right ≫ p = b)
    (hc : ∀ x : R.space, x ∈ range a.val.base ∨ x ∈ range b.val.base)
    (ho : ∀ (x : T.space) (y : S.space), a.val.base x = b.val.base y →
      ∃ z : C.space, i.val.base z = x ∧ j.val.base z = y) :
    ∃ e : Y.total ≅ R, e.hom = p := by
  have hf := Y.left_open
  have hg := Y.right_open
  have hf' : LocallyRingedSpace.IsOpenImmersion (Y.left ≫ p).val := by rw [hl]; infer_instance
  have hg' : LocallyRingedSpace.IsOpenImmersion (Y.right ≫ p).val := by rw [hr]; infer_instance
  have hi := Y.compare_injective a b p hl hr
    (fun x y h => ho x y (Eq.symm (show b.val.base y = a.val.base x from h)))
  have hp := cover_immersion Y.left Y.right p Y.cover hi
  apply onto_iso
  intro x
  rcases hc x with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · exact ⟨_,map_comp _ _ hl y⟩
  · exact ⟨_,map_comp _ _ hr y⟩

end Union

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
