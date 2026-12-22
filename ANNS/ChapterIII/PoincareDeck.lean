module

public import ANNS.ChapterIII.PoincareDiskCoordinate
public import ANNS.ChapterIII.AtlasContractible
public import ANNS.ChapterIII.LiftHolomorphic
public import Mathlib.Topology.Homotopy.Lifting

/-! # ANNS v1.2 p.516. Deck transformations in a uniformizing disk coordinate -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.PoincareDescent

open ANNS.ChapterIII.Uniformization (unit inside center flip flip_zero flip_self flip_flip
  flip_mem flip_analytic denominator)

open ComplexTangent Atlas Tangent FubiniStudy
open Hypersurface (plane)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}
    {p : Y → X} (hp : IsCoveringMap p)
    (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas)


theorem contractible_disk : ContractibleSpace (disk : Type) := by
  have h : Convex ℝ (disk : Set ℂ) := by
    have hd : (disk : Set ℂ) = Metric.ball 0 1 := by
      ext z
      exact (inside (z:=z)).symm
    rw [hd]
    exact convex_ball _ _
  exact h.contractibleSpace ⟨origin.val,origin.property⟩

/-- Express the given covering in its uniformizing coordinate. -/
def projection : disk → X := p ∘ u.e.symm

theorem projection_covers : IsCoveringMap (projection hp u) :=
  hp.comp_homeomorph u.symm.toHomeomorph

theorem proj_value (y : Y) : projection hp u (u.e y) = p y :=
  congrArg p (u.e.symm_apply_apply y)

theorem deck_holomorphic {d : disk → disk} (hc : Continuous d)
    (hd : projection hp u ∘ d = projection hp u) : diskAtlas.Regular diskAtlas d := by
  have hq : diskAtlas.Regular A (projection hp u) :=
    (Lift.projection A hp.isLocalHomeomorph).comp u.inv
  have hf : diskAtlas.Regular (Lift.atlas A hp.isLocalHomeomorph) (u.e.symm ∘ d) := by
    intro z
    apply Lift.lift A hp.isLocalHomeomorph (u.inv.continuous.comp hc).continuousAt
    change diskAtlas.RegularAt A (projection hp u ∘ d) z
    rw [hd]
    exact hq z
  intro z
  exact ((u.hol.comp hf) z).congr (Eventually.of_forall fun w ↦ u.e.apply_symm_apply (d w))

theorem deck_at {a b : disk} (hab : projection hp u a = projection hp u b) :
    ∃ d : diskAtlas.Biholo diskAtlas, d.e a = b ∧ projection hp u ∘ d.e = projection hp u := by
  let _ := contractible_disk
  let _ := diskAtlas.locally_path_connected
  let π := projection hp u
  have hπ := projection_covers hp u
  let F : C(disk,X) := ⟨π,hπ.continuous⟩
  obtain ⟨f,⟨hf,ef⟩,_⟩ := hπ.existsUnique_continuousMap_lifts F a b hab.symm
  obtain ⟨g,⟨hg,eg⟩,_⟩ := hπ.existsUnique_continuousMap_lifts F b a hab
  change π ∘ f = π at ef
  change π ∘ g = π at eg
  have inv (v w : C(disk,disk)) {x : disk} (hv : π ∘ v = π) (hw : π ∘ w = π)
      (he : v (w x) = x) : Function.LeftInverse v w := by
    have heq : v ∘ w = id := by
      apply hπ.eq_of_comp_eq (v.continuous.comp w.continuous) continuous_id _ x he
      change π ∘ (v ∘ w) = π ∘ id
      rw [← Function.comp_assoc,hv,hw,Function.comp_id]
    exact fun z ↦ congrFun heq z
  exact ⟨⟨⟨f,g,inv g f eg ef ((congrArg g hf).trans hg),
      inv f g ef eg ((congrArg f hg).trans hf)⟩,
      deck_holomorphic hp u f.continuous ef,deck_holomorphic hp u g.continuous eg⟩,hf,ef⟩

end ANNS.ChapterIII.ComplexGeometry.PoincareDescent
