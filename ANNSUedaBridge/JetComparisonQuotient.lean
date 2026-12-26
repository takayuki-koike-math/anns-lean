module

public import ANNSUedaBridge.JetComparisonComponents
public import ANNSUedaBridge.FormalTensorFunctors

/-! # ANNS IV.2.28. Functorial quotients and the actual finite projections of IV.2.19 -/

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



/-- Use the quotient functor from IV.2.19, with the finite order last. -/
abbrev jetMap (J : DefiningIdeal R) (f : M ⟶ N) (n : ℕ) :
    Powers.quotient J M n ⟶ Powers.quotient J N n := Powers.onQuotient J n f

theorem jetMap_proj (J : DefiningIdeal R) (f : M ⟶ N) (n : ℕ) :
    Powers.proj J M n ≫ jetMap J f n = f ≫ Powers.proj J N n :=
  Powers.proj_map J n f

/-- Computing the same coefficient by quotienting the completed module by the
extended specified ideal, then using the finite comparison of IV.2.19. -/
theorem coefficient_quotient (A : ANM) {F : Sh A.X} (hF : Coherent F) (q n : ℕ) :
    coefficient A hF q n =
      (groups A.I.base q).map ((additive (object A.I)).map (Powers.formalProjection A.I F n)) ≫
        (groups A.I.base q).map (Powers.finiteIso A.complex A.coherent hF n).hom := by
  rw [← Functor.map_comp,Powers.finiteIso_proj]
  rfl

end JetCohomology
end ANNS.ChapterIV.SteinLimit
