module

public import ANNSUedaBridge.FormalModuleLimit
public import ANNSUedaBridge.FormalModuleDiagram

/-! # ANNS IV.2.19. The inverse limit in the definition of completion, and comparison with the canonical map -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

open CategoryTheory.Limits
namespace Powers

/-- IV.2.17–19. The underlying additive sheaf is the limit of the
topological inverse images of the actual quotient sheaves M/I^(n+1) M. -/
def analyticLimit (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) :
    IsLimit (analyticCone h hj hm) := by
  letI := preserves_towers (object J)
  exact (IsLimit.postcomposeInvEquiv (systemIso h hj hm)
    ((additive (object J)).mapCone (cone J M))).symm
    (isLimitOfPreserves (additive (object J)) (isLimit h hj hm))

theorem projection_of_restriction (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (n : ℕ) :
    restrictionMap J M ≫ (analyticCone h hj hm).π.app (op n) =
      (invImage J).map ((additive R).map (proj J M n)) := by
  have := finite_pull h hj hm n
  apply (cancel_mono (restrictionMap J (quotient J M n))).mp
  rw [Category.assoc,analytic_projection]
  exact (restrictionMap_natural J (proj J M n)).symm

def limitIso (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) :
    (additive (object J)).obj (sheaf J M) ≅ limit (inverseSystem J M) :=
  (analyticLimit h hj hm).conePointUniqueUpToIso (limit.isLimit _)

theorem limitIso_proj (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (n : ℕ) :
    (limitIso h hj hm).hom ≫ limit.π (inverseSystem J M) (op n) =
      (analyticCone h hj hm).π.app (op n) :=
  (limit.isLimit (inverseSystem J M)).fac _ _
end Powers

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
