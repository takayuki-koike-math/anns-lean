module

public import ANNSUedaBridge.JetKernelSource

/-! # ANNS IV.2.29. Detection by all finite restrictions and the additive kernel -/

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


variable (A : ANM) [CompactSpace A.center.space] {F : Sh A.X}
    (hF : Coherent F) (q : ℕ)

theorem coefficients_ext {x y : onFormal A.I F q}
    (e : ∀ n, coefficient A hF q n x = coefficient A hF q n y) :
    x = y := by
  apply (ConcreteCategory.bijective_of_isIso (jetComparison A hF q).hom).1
  apply Concrete.limit_ext (jets A.I F q)
  intro i
  change limit.π (jets A.I F q) (op i.unop) ((jetComparison A hF q).hom x) =
    limit.π (jets A.I F q) (op i.unop) ((jetComparison A hF q).hom y)
  rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,jetComparison_proj]
  exact e i.unop

include hF

theorem rhoHat_eq_iff (x y : onCenter A.I F q) :
    rhoHat A.I F q x = rhoHat A.I F q y ↔ ∀ n, rho A.I F q n x = rho A.I F q n y := by
  constructor
  · intro e n
    rw [← rhoHat_coefficient A hF q n,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,e]
  · intro e
    apply coefficients_ext A hF q
    intro n
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,rhoHat_coefficient]
    exact e n

theorem rhoHat_zero_iff (x : onCenter A.I F q) :
    rhoHat A.I F q x = 0 ↔ ∀ n, rho A.I F q n x = 0 := by
  simpa only [map_zero] using rhoHat_eq_iff A hF q x 0

theorem equation_284_add :
    (rhoHat A.I F q).hom.ker = ⨅ n, (rho A.I F q n).hom.ker := by
  ext x
  rw [AddSubgroup.mem_iInf]
  exact rhoHat_zero_iff A hF q x

end JetCohomology
end ANNS.ChapterIV.SteinLimit
