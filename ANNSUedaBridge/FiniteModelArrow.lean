module

public import ANNSUedaBridge.FiniteModelPowers

/-! # ANNS IV.2.1, 3. The uniquely induced map of each pair of closed jets -/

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

open JetStage
variable {m n : ℕ}

variable (f : A ⟶ B) (n : ℕ)

def finiteMap : (A.jet n).obj ⟶ (B.jet n).obj :=
  (thick B.I n).lift _ (act_kills_jet f n)

theorem finiteMap_over : finiteMap f n ≫ B.jetIn n = act f (A.jetIn n) (A.jet_centered n) :=
  (thick B.I n).lift_comp _ _

theorem finiteMap_unique (g : (A.jet n).obj ⟶ (B.jet n).obj) :
    g = finiteMap f n ↔ g ≫ B.jetIn n = act f (A.jetIn n) (A.jet_centered n) := by
  rw [← finiteMap_over]
  exact (cancel_mono (B.jetIn n)).symm

theorem finiteMap_rep (r : Rep A B) :
    finiteMap r.arrow n ≫ B.jetIn n =
      into (A.jetIn n) ((A.jet_centered n).inside r) ≫ r.map :=
  finiteMap_over _ _

theorem finiteMap_base (r : Rep A B) (p : (thick A.I n).base) :
    (thick B.I n).j ((finiteMap r.arrow n).val.base p) =
      r.map.val.base ⟨p.val, r.covers (A.jet_centered n p)⟩ :=
  (congrArg (fun u : (A.jet n).obj ⟶ B.X => u.val.base p) (finiteMap_over r.arrow n)).trans
    (r.acts_base _ ((A.jet_centered n).inside r) p)

theorem finiteMap_id (A : ANM) : finiteMap (𝟙 A) n = 𝟙 (A.jet n).obj := by
  symm
  apply (finiteMap_unique _ _ _).mpr
  rw [Category.id_comp,act_id]

theorem finiteMap_comp (g : B ⟶ C) :
    finiteMap (f ≫ g) n = finiteMap f n ≫ finiteMap g n := by
  symm
  apply (finiteMap_unique _ _ _).mpr
  rw [Category.assoc,finiteMap_over,← act_pre,act_comp]
  exact act_congr _ _ _ (finiteMap_over f n)

end ANM
end
end ANNS.ChapterIV