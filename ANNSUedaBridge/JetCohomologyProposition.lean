module

public import ANNSUedaBridge.JetCohomologyEquation

/-! # ANNS IV.2.28. Proposition IV.2.28 for a model with compact reduced center -/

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

theorem compact_support_of_center (A : ANM) [CompactSpace A.center.space] :
    IsCompact A.support := by
  rw [← A.radical_support]
  exact isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace A.center.space))

/-- Proposition IV.2.28. Choose the model on which the given coherent
representative is defined. Compactness is imposed on the reduced center,
while the jets use the original, possibly nonradical, ideal. -/
theorem proposition_2_28 (A : ANM) [CompactSpace A.center.space]
    {F : Sh A.X} (hF : Coherent F) (q : ℕ) :
    IsIso (comparisonMap A.complex A.coherent hF q) :=
  comparison_iso A.complex A.coherent hF (compact_support_of_center A) q

def jetComparison (A : ANM) [CompactSpace A.center.space]
    {F : Sh A.X} (hF : Coherent F) (q : ℕ) :
    (groups A.I.base q).obj (completed A.I F) ≅ limit (jets A.I F q) :=
  equation_283 A.complex A.coherent hF (compact_support_of_center A) q

theorem jetComparison_proj (A : ANM) [CompactSpace A.center.space]
    {F : Sh A.X} (hF : Coherent F) (q n : ℕ) :
    (jetComparison A hF q).hom ≫ limit.π (jets A.I F q) (op n) =
      (groups A.I.base q).map
        ((Powers.analyticCone A.complex A.coherent hF).π.app (op n)) :=
  comparison_proj A.complex A.coherent hF q n

/-- The compatibility between (282) and (283) after identifying the
source of (282) with cohomology of the inverse image. -/
theorem restriction_proj (A : ANM) [CompactSpace A.center.space]
    {F : Sh A.X} (hF : Coherent F) (q n : ℕ) :
    (groups A.I.base q).map (restrictionMap A.I F) ≫
      (jetComparison A hF q).hom ≫ limit.π (jets A.I F q) (op n) =
    (groups A.I.base q).map
      ((invImage A.I).map ((additive A.X).map (Powers.proj A.I F n))) := by
  rw [jetComparison_proj,← Functor.map_comp,Powers.projection_of_restriction]

end JetCohomology
end ANNS.ChapterIV.SteinLimit
