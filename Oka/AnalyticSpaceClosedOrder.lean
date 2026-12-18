module

public import Oka.AnalyticSpaceAnnihilatorSupport

/-! Inclusions of analytic subspaces and the ideal criterion for Cartesian squares. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

namespace ClosedIdeal
section
variable {F G : ClosedIdeal X} (e : F.ideal ≤ G.ideal)
include e in
theorem killed_of_le : F.Killed G.inclusion := fun z => (e _).trans (G.killed z)

def transition : G.space ⟶ F.space := F.descend _ (killed_of_le e)

theorem transition_comp : transition e ≫ F.inclusion = G.inclusion :=
  F.descend_comp _ (killed_of_le e)

theorem immersion_transition : ClosedImmersion (transition e) :=
  F.immersion.of_comp (by rw [transition_comp]; exact G.immersion)

theorem transition_onto (l : G.locus = F.locus) : Function.Surjective (transition e).base := by
  intro z
  have t : F.inclusion.base z ∈ G.locus := l.symm ▸ (show F.inclusion.base z ∈ F.locus from
    (show (z : F.locus).val ∈ F.locus from (z : F.locus).property))
  let y : G.space := (⟨F.inclusion.base z,t⟩ : G.locus)
  exact ⟨y,F.immersion.closed.injective (base_apply (transition_comp e) y)⟩

theorem transition_iso_iff : IsIso (transition e) ↔ F = G := by
  constructor
  · intro u
    apply ClosedIdeal.ext
    suffices F.ideal = G.ideal from congrFun this
    apply le_antisymm e
    apply le_of_killed
    have a := G.killed.comp G (inv (transition e))
    rw [← transition_comp e,IsIso.inv_hom_id_assoc] at a
    exact a
  rintro rfl
  have p : transition e = 𝟙 _ := (cancel_mono F.inclusion).mp
    ((transition_comp e).trans (Category.id_comp _).symm)
  rw [p]
  infer_instance
end

theorem pullback_iff {F : ClosedIdeal Y} {G : ClosedIdeal X} {f : X ⟶ Y}
    {d : G.space ⟶ F.space} (h : G.inclusion ≫ f = d ≫ F.inclusion) :
    IsPullback G.inclusion d f F.inclusion ↔ G = F.inverse f := by
  constructor
  · intro sq
    apply ClosedIdeal.ext
    suffices e : G.ideal = (F.inverse f).ideal from congrFun e
    apply le_antisymm
    · apply le_of_killed
      rw [← sq.lift_fst _ _ (F.square f)]
      exact G.killed.comp G _
    apply le_of_killed
    apply (F.inverse_iff f _).mpr
    rw [h]
    exact F.killed.comp F d
  intro e
  obtain ⟨p,w⟩ := ClosedIdeal.of_inverse f e
  have t : d = p := (cancel_mono F.inclusion).mp (h.symm.trans w.w)
  exact t.symm ▸ w
end ClosedIdeal
end Oka.Grauert.AnalyticSpace
