module

public import ANNS.ChapterIII.CurvePlaneAutomorphism

/-! # ANNS III.2.178. Every plane covering of a curve is a translation covering -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

variable (hp : IsCoveringMap p) (ha : Lift.LocalBiholo A hp.isLocalHomeomorph line)

include ha in
theorem deck_translations (he : p z = p w) (u : ℂ) : p (u+z) = p (u+w) := by
  obtain ⟨e,he',hc⟩ := cover_equiv hp hp ha ha he.symm
  by_cases hz : z = w
  · rw [hz]
  have hf : ∀ a : ℂ, e.e a ≠ a := by
    intro a h
    apply hz
    have hd : (e.e : ℂ → ℂ) = id :=
      hp.eq_of_comp_eq e.hol.continuous continuous_id hc a h
    exact (congrFun hd z).symm.trans he'
  have ht : e.e (u+z) = u+w := by
    rw [translation_of_free e hf,add_assoc,← translation_of_free e hf,he']
  exact (congrFun hc (u+z)).symm.trans (congrArg p ht)

include ha in
theorem periodic_of_plane [ConnectedSpace X] : PeriodicCover p := by
  let _ := A.locally_path_connected
  let _ : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hs : Surjective p := by
    intro x
    obtain ⟨z,hz⟩ := hp.comp_subtypeVal_pathComponent_surjective 0 x
    exact ⟨z,hz⟩
  refine ⟨hp.isOpenMap.isQuotientMap hp.continuous hs,?_,fun h => deck_translations hp ha h⟩
  let h := hp.isLocalHomeomorph
  exact ⟨_,(h.localInverseAt 0).open_target.mem_nhds h.self_mem_localInverseAt_target,by
    have hi := (h.localInverseAt 0).symm.injOn
    rw [h.localInverseAt_symm] at hi
    exact hi⟩

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
