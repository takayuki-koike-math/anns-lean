module

public import ANNSUedaBridge.JetComparisonQuotient

/-! # ANNS IV.2.28. Functoriality of the system of quotients and its cohomology -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}
open FormalSpace
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}
attribute [local instance] centerModule jetModule formalModule



theorem jetMap_id (J : DefiningIdeal R) (M : Sh R) (n : ℕ) :
    jetMap J (𝟙 M) n = 𝟙 _ :=
  (Powers.finiteStage J n).map_id M

theorem jetMap_comp (J : DefiningIdeal R) (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    jetMap J (f ≫ g) n = jetMap J f n ≫ jetMap J g n :=
  (Powers.finiteStage J n).map_comp f g

theorem jetMap_down (J : DefiningIdeal R) (f : M ⟶ N) (d : m ≤ n) :
    Powers.down J M d ≫ jetMap J f m = jetMap J f n ≫ Powers.down J N d := by
  rw [← cancel_epi (Powers.proj J M n),← Category.assoc,← Category.assoc,
    Powers.proj_down,jetMap_proj,jetMap_proj,Category.assoc,Powers.proj_down]

def quotientSystemMap (J : DefiningIdeal R) (f : M ⟶ N) :
    Powers.stages J M ⟶ Powers.stages J N where
  app i := jetMap J f i.unop
  naturality _ _ g := jetMap_down J f (leOfHom g.unop)

def inverseMap (J : DefiningIdeal R) (f : M ⟶ N) :
    Powers.inverseSystem J M ⟶ Powers.inverseSystem J N :=
  Functor.whiskerRight (quotientSystemMap J f) (additive R ⋙ invImage J)

def inducedJets (J : DefiningIdeal R) (f : M ⟶ N) (q : ℕ) :
    jets J M q ⟶ jets J N q :=
  Functor.whiskerRight (inverseMap J f) (groups J.base q)

def inducedCompletion (J : DefiningIdeal R) (f : M ⟶ N) :
    completed J M ⟶ completed J N :=
  (additive (object J)).map (morphism J f)

end JetCohomology
end ANNS.ChapterIV.SteinLimit
