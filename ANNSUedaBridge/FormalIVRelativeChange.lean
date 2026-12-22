module

public import ANNSUedaBridge.FormalIVDirectAdjunction
public import ANNSUedaBridge.FormalIVExtensionComposition
public import ANNSUedaBridge.FormalIVRelativeAdjoint
public import ANNSUedaBridge.FormalIVBaseChange

/-! # ANNS IV.2.16. Base change along the actual inclusion of thickenings -/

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
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

variable {F : Sh (stage R m)} {G : Sh (stage R n)}

/-- Extension of scalars from the m-th thickening to the n-th. -/
abbrev tensorStage (d : n ≤ m) (F : Sh (stage R m)) :=
  (Modules.inverse (relative R d)).obj F

/-- The adjunction along the inclusion, using the full faithfulness of
the direct image into the common space. -/
def transitionEquiv (d : n ≤ m) (F : Sh (stage R m)) (G : Sh (stage R n)) :
    (tensorStage d F ⟶ G) ≃ (extension R m F ⟶ extension R n G) :=
  Compare.descend (Modules.proposition_3_99_ii (relative R d))
    (fullDirect (thick (ideal R) m) (support_stage R m)) (imageComp R d) F G

abbrev induced (d : n ≤ m) (f : extension R m F ⟶ extension R n G) :
    tensorStage d F ⟶ G := (transitionEquiv d F G).symm f

def relativeIso (d : n ≤ m) (F : Sh (stage R m)) :
    onStage (extension R m F) n ≅ tensorStage d F :=
  Compare.comparison (Modules.proposition_3_99_ii (relative R d))
    (Modules.proposition_3_99_ii (thick (ideal R) n).ambient)
    (fullDirect (thick (ideal R) m) (support_stage R m)) (imageComp R d) F

theorem relativeIso_hom (d : n ≤ m) (f : extension R m F ⟶ extension R n G) :
    (relativeIso d F).hom ≫ induced d f = onQuotient f :=
  Compare.comparison_hom (Modules.proposition_3_99_ii (relative R d))
    (Modules.proposition_3_99_ii (thick (ideal R) n).ambient)
    (fullDirect (thick (ideal R) m) (support_stage R m)) (imageComp R d)
    (X := F) (Y := G) f

theorem induced_iff (d : n ≤ m) (f : extension R m F ⟶ extension R n G) :
    IsIso (induced d f) ↔ IsIso (onQuotient f) := by
  rw [← relativeIso_hom d f]
  exact (isIso_comp_left_iff _ _).symm

theorem induced_quotient (d : n ≤ m) (f : extension R m F ⟶ extension R n G) :
    IsIso (induced d f) ↔ QuotientMap n f :=
  (induced_iff d f).trans (onQuotient_iff f)

end FormalModules

end ANNS.ChapterIV.SteinLimit
