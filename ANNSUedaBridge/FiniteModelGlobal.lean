module

public import ANNSUedaBridge.FiniteModelTower

/-! # ANNS IV.2.1, 3. Comparison with the existing map of closed jets on the ambient spaces -/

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

variable {a : A.X ⟶ B.X} {b : B.X ⟶ C.X}

/-- A global ideal-preserving map determines a germ. -/
def globalRep (h : A.I.Pulls B.I a) : Rep A B where
  dom := ⊤
  covers := fun _ _ => trivial
  map := A.X.inclusion ⊤ ≫ a
  respects := by
    rw [Respects,Resolution.extend_comp]
    exact Below.extension ((below_pulls _ _ _).mpr h) _

theorem globalRep_acts (h : A.I.Pulls B.I a) (u : T ⟶ A.X)
    (k : Inside u (globalRep h).dom) : (globalRep h).acts u k = u ≫ a := by
  change into u k ≫ (A.X.inclusion ⊤ ≫ a) = _
  rw [← Category.assoc]
  exact congrArg (fun t => t ≫ a) (into_comp u k)

theorem act_global (h : A.I.Pulls B.I a) {u : T ⟶ A.X} (k : A.Centered u) :
    act (globalRep h).arrow u k = u ≫ a := globalRep_acts h u (k.inside _)

theorem global_id (A : ANM) :
    (globalRep (A:=A) (B:=A) (pulls_id A.I)).arrow = 𝟙 A := by
  rw [← Rep.arrow_identity]
  apply Rep.arrow_eq.mpr
  apply Rep.Agree.of_forall
  intro T u k l
  rw [globalRep_acts,Category.comp_id,Rep.acts_identity]

theorem global_comp (h : A.I.Pulls B.I a) (k : B.I.Pulls C.I b) :
    (globalRep (A:=A) (B:=C) (pulls_comp h k)).arrow = (globalRep h).arrow ≫ (globalRep k).arrow := by
  rw [← Rep.arrow_comp]
  apply Rep.arrow_eq.mpr
  apply Rep.Agree.of_forall
  intro T u v w
  rw [globalRep_acts,Rep.acts_comp,globalRep_acts,globalRep_acts,Category.assoc]

/-- The new functor specializes to the previously constructed closed-jet
map when a global representative is available. -/
theorem finiteMap_global (h : A.I.Pulls B.I a) (n : ℕ) :
    finiteMap (globalRep h).arrow n = JetStage.jetMap h n := by
  symm
  apply (finiteMap_unique _ _ _).mpr
  rw [act_global]
  exact jetMap_over h n

end ANM
end
end ANNS.ChapterIV