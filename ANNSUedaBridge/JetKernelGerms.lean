module

public import ANNSUedaBridge.JetKernelDefinition

/-! # ANNS IV.2.29. Equation (284) on the colimit over all representative neighborhoods -/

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


variable (A : ANM) [CompactSpace A.center.space] (F : Sh A.X) (q : ℕ)

/-- This is II.3.112 specialized to a representative of the analytic germ. -/
def germIso : colimit (neighborhoodGroups A.I F q) ≅ onCenter A.I F q :=
  analyticIso A.complex (compact_support_of_center A) F q

theorem germIso_apply
    (V : Along.Neighborhood (X := A.X.space.toTopCat) A.support)
    (x : Along.ambient ((additive A.X).obj F) V.val q) :
    (germIso A F q).hom (colimit.ι (neighborhoodGroups A.I F q) (op V) x) =
      Along.theta (X := A.X.space.toTopCat) V.property ((additive A.X).obj F) q x :=
  Along.comparison_apply (X := A.X.space.toTopCat) V x

def germRho (n : ℕ) :
    colimit (neighborhoodGroups A.I F q) ⟶ onJet A.I F q n :=
  (germIso A F q).hom ≫ rho A.I F q n

def germRhoHat :
    colimit (neighborhoodGroups A.I F q) ⟶ onFormal A.I F q :=
  (germIso A F q).hom ≫ rhoHat A.I F q

variable {F} (hF : Coherent F)
include hF

theorem germRhoHat_proj (n : ℕ) :
    germRhoHat A F q ≫ (jetComparison A hF q).hom ≫
      limit.π (jets A.I F q) (op n) = germRho A F q n := by
  rw [germRhoHat,Category.assoc,jetComparison_proj]
  exact congrArg ((germIso A F q).hom ≫ ·) (rhoHat_coefficient A hF q n)

/-- Formula (284) with the literal colimit over all neighborhoods as source. -/
theorem equation_284_germs :
    (germRhoHat A F q).hom.ker = ⨅ n, (germRho A F q n).hom.ker := by
  apply AddSubgroup.ext
  intro x
  rw [AddSubgroup.mem_iInf]
  exact rhoHat_zero_iff A hF q ((germIso A F q).hom x)

end JetCohomology
end ANNS.ChapterIV.SteinLimit
