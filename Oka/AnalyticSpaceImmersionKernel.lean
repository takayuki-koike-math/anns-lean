module

public import Oka.AnalyticSpaceImmersionStable

/-! The defining ideal of any cartesian inverse image is the pulled ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

@[ext] theorem ClosedIdeal.ext {F G : ClosedIdeal Y} (h : ∀ y, F.ideal y = G.ideal y) :
    F = G := by
  obtain ⟨F,hF⟩ := F
  obtain ⟨G,hG⟩ := G
  have e : F = G := funext h
  subst G
  rfl

theorem ClosedIdeal.le_of_killed {F G : ClosedIdeal Y} (k : F.Killed G.inclusion) :
    F.ideal ≤ G.ideal := by
  intro y
  by_cases h : G.ideal y = ⊤
  · exact h.symm ▸ le_top
  let t : G.space := (⟨y,h⟩ : G.locus)
  exact (k t).trans (G.kernel t).le

namespace ClosedImmersion
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}
variable (h : ClosedImmersion i) (sq : IsPullback j g f i)

theorem defining_pullback : (h.stable sq).defining = h.inverse f := by
  apply ClosedIdeal.ext
  suffices (h.stable sq).defining.ideal = (h.inverse f).ideal from congrFun this
  apply le_antisymm
  · apply ClosedIdeal.le_of_killed
    let l := sq.lift _ _ (h.square f)
    rw [← sq.lift_fst _ _ (h.square f)]
    exact ClosedIdeal.Killed.comp (h.stable sq).defining (f := j) (ProperImage.to_kernel j) l
  exact (ProperImage.killed_iff j (h.stable sq).proper _).mp
    (h.cone f (PullbackCone.mk j g sq.w))

include sq in
theorem kernel_pullback (w : W) : RingHom.ker (j.stalkMap w) =
    (h.inverse f).ideal (j.base w) := by
  rw [← h.defining_pullback sq]
  exact ((h.stable sq).defining_kernel w).symm
end ClosedImmersion
end Oka.Grauert.AnalyticSpace
