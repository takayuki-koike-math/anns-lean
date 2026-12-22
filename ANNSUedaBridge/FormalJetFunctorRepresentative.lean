module

public import ANNSUedaBridge.FormalJetFunctorDefinition
public import ANNSUedaBridge.FormalSpaceFiniteOver

/-! # ANNS IV.2.21, 25–26. Comparison with the original germ over its ambient target -/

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

open JetStage FormalSpace
variable {m n : ℕ}

theorem formalMap_over (f : A ⟶ B) :
    formalMap f ≫ B.formalIn = act f A.formalIn A.formal_centered := by
  apply Colimit.hom_ext
  intro n
  change A.toFormal n ≫ formalMap f ≫ B.formalIn =
    A.toFormal n ≫ act f A.formalIn A.formal_centered
  rw [← Category.assoc,formalMap_finite,Category.assoc,toFormal_over,finiteMap_over,← act_pre]
  exact act_congr _ _ _ (A.toFormal_over n).symm

theorem formalMap_rep (f : Rep A B) :
    formalMap f.arrow ≫ B.formalIn =
      into A.formalIn (A.formal_centered.inside f) ≫ f.map :=
  formalMap_over _

theorem formalMap_global {a : A.X ⟶ B.X} (h : A.I.Pulls B.I a) :
    formalMap (globalRep h).arrow ≫ B.formalIn = A.formalIn ≫ a :=
  (formalMap_over _).trans (act_global h _)

theorem formalMap_base (r : Rep A B) (p : A.I.base) :
    B.I.j ((formalMap r.arrow).val.base p) = r.map.val.base ⟨p.val,r.covers p.property⟩ :=
  (congrArg (fun u : A.formalJet.obj ⟶ B.X => u.val.base p)
    (formalMap_over r.arrow)).trans (r.acts_base _ (A.formal_centered.inside r) p)

/-- On the underlying support the formal map agrees with the map of reduced centers. -/
theorem formalMap_center (f : A ⟶ B) (p : A.radical.base) :
    B.I.j ((formalMap f).val.base ⟨p.val,A.center_centered p⟩) =
      B.radical.j ((centerMap f).val.base p) := by
  obtain ⟨r,rfl⟩ := representative f
  exact (formalMap_base r _).trans (r.centerMap_base p).symm

def formalTransition (n : ℕ) :
    proposition_2_3 n ⋙ Intrinsic.embed ⟶ proposition_2_25 where
  app A := ObjectProperty.homMk (A.toFormal n)
  naturality _ _ f := Intrinsic.forgetful.map_injective (formalMap_finite f n).symm

end ANM
end
end ANNS.ChapterIV