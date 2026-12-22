module

public import ANNSUedaBridge.FormalTensorImage
public import ANNSUedaBridge.FormalTensorCokernel
public import ANNSUedaBridge.FormalModuleAnalyticLimit

/-! # ANNS IV.2.19. Finite quotient formula, with the genuine topological inverse image -/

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

/-- Quotient of the completed sheaf by the (n+1)-st power of the
extended ideal. The quotient is taken over the completed structure sheaf. -/
abbrev formalQuotient (J : DefiningIdeal R) (M : Sh R) (n : ℕ) : Sh (object J) :=
  quotient (extendedIdeal J) (sheaf J M) n

abbrev formalProjection (J : DefiningIdeal R) (M : Sh R) (n : ℕ) :
    sheaf J M ⟶ formalQuotient J M n :=
  proj (extendedIdeal J) (sheaf J M) n

variable (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)

/-- IV.2.19. The module version, using the completed action on the
inverse image exhibited by inverseImageIso. -/
def quotientIso (n : ℕ) :
    formalQuotient J M n ≅ sheaf J (quotient J M n) := by
  have := Completed.epi h hj (proj J M n) hm (quotient_coherent h hj hm n)
  exact Constraint.quotientIso (R:=object J) (condition (extendedIdeal J) (sheaf J M) n)
    (morphism J (proj J M n)) (completed_kernel h hj hm n)

theorem quotientIso_proj (n : ℕ) :
    formalProjection J M n ≫ (quotientIso h hj hm n).hom = morphism J (proj J M n) := by
  have := Completed.epi h hj (proj J M n) hm (quotient_coherent h hj hm n)
  exact Constraint.quotientIso_hom (R:=object J) (condition (extendedIdeal J) (sheaf J M) n)
    (morphism J (proj J M n)) (completed_kernel h hj hm n)

/-- The same formula with the literal j⁻¹ of sheaves of abelian groups. -/
def finiteIso (n : ℕ) :
    (additive (object J)).obj (formalQuotient J M n) ≅
      (invImage J).obj ((additive R).obj (quotient J M n)) :=
  (additive (object J)).mapIso (quotientIso h hj hm n) ≪≫ (inverseImageIso h hj hm n).symm

theorem finiteIso_proj (n : ℕ) :
    (additive (object J)).map (formalProjection J M n) ≫ (finiteIso h hj hm n).hom =
      (analyticCone h hj hm).π.app (op n) := by
  let u := inverseImageIso h hj hm n
  apply (cancel_mono u.hom).mp
  refine Eq.trans ?_ (analytic_projection h hj hm n).symm
  change ((additive (object J)).map (formalProjection J M n) ≫
      (additive (object J)).map (quotientIso h hj hm n).hom ≫ u.inv) ≫ u.hom = _
  rw [Category.assoc,Category.assoc,u.inv_hom_id,Category.comp_id,← Functor.map_comp,quotientIso_proj]

theorem finiteIso_restrict (n : ℕ) :
    restrictionMap J M ≫ (additive (object J)).map (formalProjection J M n) ≫
      (finiteIso h hj hm n).hom = (invImage J).map ((additive R).map (proj J M n)) := by
  rw [finiteIso_proj,projection_of_restriction]

end Powers


end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
