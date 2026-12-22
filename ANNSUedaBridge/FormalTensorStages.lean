module

public import ANNSUedaBridge.FormalTensorQuotient

/-! # ANNS IV.2.19. Compatibility of the quotient isomorphisms in all orders -/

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

theorem quotientIso_down (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (d : m ≤ n) :
    down (extendedIdeal J) (sheaf J M) d ≫ (quotientIso h hj hm m).hom =
      (quotientIso h hj hm n).hom ≫ morphism J (down J M d) := by
  apply (cancel_epi (formalProjection J M n)).mp
  rw [← Category.assoc,← Category.assoc,quotientIso_proj,← morphism_comp,proj_down]
  rw [proj_down J M d]
  exact quotientIso_proj h hj hm m

def stageIso (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) :
    stages (extendedIdeal J) (sheaf J M) ≅ system J M :=
  NatIso.ofComponents (fun i => quotientIso h hj hm i.unop)
    (fun f => quotientIso_down h hj hm (leOfHom f.unop))

def finiteNatIso (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) :
    stages (extendedIdeal J) (sheaf J M) ⋙ additive (object J) ≅ inverseSystem J M :=
  Functor.isoWhiskerRight (stageIso h hj hm) (additive (object J)) ≪≫ (systemIso h hj hm).symm

theorem finiteNatIso_app (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (n : ℕ) : (finiteNatIso h hj hm).hom.app (op n) = (finiteIso h hj hm n).hom := rfl

/-- The cones of the actual quotients of the completed module and of
the completed analytic quotients have the same vertex. -/
def quotientCone (J : DefiningIdeal R) (M : Sh R) :
    Cone (stages (extendedIdeal J) (sheaf J M)) where
  pt := sheaf J M
  π := {
    app := fun n => formalProjection J M n.unop
    naturality := by
      intro n m f
      change 𝟙 _ ≫ formalProjection J M m.unop =
        formalProjection J M n.unop ≫ down (extendedIdeal J) (sheaf J M) (leOfHom f.unop)
      rw [Category.id_comp,formalProjection,formalProjection,proj_down] }

def quotientLimit (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M) :
    IsLimit (quotientCone J M) := by
  apply (IsLimit.postcomposeHomEquiv (stageIso h hj hm) (quotientCone J M)).toFun
  refine IsLimit.ofIsoLimit (isLimit h hj hm) (Cone.ext (Iso.refl _) ?_)
  intro i
  rw [Iso.refl_hom,Category.id_comp]
  exact (quotientIso_proj h hj hm i.unop).symm

end Powers


end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
