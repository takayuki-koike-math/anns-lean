module

public import ANNSUedaBridge.LerayCofinal
public import ANNSUedaBridge.JetKernelGerms

/-! # ANNS IV.1.22. Restriction from neighbourhoods to the compact centre -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit.NeighborhoodCohomology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology FormalPrinciple.Change
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
open JetCohomology

variable (A : ANM) [CompactSpace A.center.space] {F : Sh A.X}


/-- Proposition IV.1.22. A coherent representative admits cofinal finite Leray
refinements along the compact centre. In every degree, the canonical restriction
from the colimit over its neighbourhoods to the inverse image sheaf is an
isomorphism. Its value on a representative is given by `germIso_apply`. -/
theorem proposition_1_22 (hF : Coherent F) :
    Along.definition_3_111 (X:=A.X.space.toTopCat) A.support ((additive A.X).obj F) ∧
      ∀ q : ℕ, IsIso (Along.comparison (X:=A.X.space.toTopCat)
        A.support ((additive A.X).obj F) q) :=
  ⟨cofinal_leray A hF,fun q => inferInstanceAs (IsIso (germIso A F q).hom)⟩

end ANNS.ChapterIV.SteinLimit.NeighborhoodCohomology
