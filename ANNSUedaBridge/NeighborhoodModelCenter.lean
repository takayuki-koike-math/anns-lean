module

public import ANNSUedaBridge.NeighborhoodModelVanishes

/-! # ANNS IV.1.1–6. The induced holomorphic morphism between reduced centers -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace ANM

variable {R S T L : LocRingSpC} {A B C D : ANM}
    {U V W : Opens R.space}

variable (f : A ⟶ B)

theorem act_kills_center :
    B.radical.Vanishes (act f A.radical.inclusionMap A.center_centered) :=
  (B.kills_radical_iff _ A.center_reduced).mpr
    ((act_respects f A.center_centered).kills A.center_kills)

/-- Lemma IV.1.4. The map on reduced spaces is the unique restriction
of the representative, and is independent of its domain. -/
theorem lemma_1_4 (g : Rep A B) :
    ∃! u : A.center ⟶ B.center,
      u ≫ B.radical.inclusionMap =
        g.acts A.radical.inclusionMap (A.center_centered.inside g) :=
  (B.radical.universal _).mp (act_kills_center g.arrow)

def centerMap : A.center ⟶ B.center :=
  B.radical.lift _ (act_kills_center f)

theorem centerMap_comp :
    centerMap f ≫ B.radical.inclusionMap =
      act f A.radical.inclusionMap A.center_centered :=
  B.radical.lift_comp _ _

theorem Rep.centerMap_base (g : Rep A B) (p : A.radical.base) :
    B.radical.j ((centerMap g.arrow).val.base p) =
      g.map.val.base ⟨p.val, g.covers (A.center_centered p)⟩ := by
  have e := congrArg (fun u : A.center ⟶ B.X => u.val.base p) (centerMap_comp g.arrow)
  exact e.trans (g.acts_base _ (A.center_centered.inside g) p)

theorem centerMap_id (A : ANM) : centerMap (𝟙 A) = 𝟙 A.center := by
  apply (cancel_mono A.radical.inclusionMap).mp
  rw [centerMap_comp,act_id,Category.id_comp]

theorem centerMap_composite (g : B ⟶ C) :
    centerMap (f ≫ g) = centerMap f ≫ centerMap g := by
  apply (cancel_mono C.radical.inclusionMap).mp
  rw [centerMap_comp,act_comp,Category.assoc,centerMap_comp,← act_pre]
  exact act_congr _ _ _ (centerMap_comp f).symm

/-- Functor of reduced centers. -/
def centerFunctor : ANM ⥤ LocRingSpC where
  obj := center
  map := centerMap
  map_id := centerMap_id
  map_comp := centerMap_composite

end ANM
end
end ANNS.ChapterIV