module

public import ANNSUedaBridge.FormalTensorStages

/-! # ANNS IV.2.19. Naturality of the finite quotient formula in a morphism of analytic modules -/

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

def onQuotient (J : DefiningIdeal R) (n : ℕ) (f : M ⟶ N) :
    quotient J M n ⟶ quotient J N n :=
  cokernel.desc (inc J M n) (f ≫ proj J N n) (by
    rw [← Category.assoc,← along_comp,Category.assoc,
      show inc J N n ≫ proj J N n = 0 from cokernel.condition _,comp_zero])

theorem proj_map (J : DefiningIdeal R) (n : ℕ) (f : M ⟶ N) :
    proj J M n ≫ onQuotient J n f = f ≫ proj J N n := cokernel.π_desc _ _ _

def finiteStage (J : DefiningIdeal R) (n : ℕ) : Sh R ⥤ Sh R where
  obj M := quotient J M n
  map f := onQuotient J n f
  map_id M := by
    apply (cancel_epi (proj J M n)).mp
    rw [proj_map,Category.id_comp,Category.comp_id]
  map_comp {M _ _} f g := by
    apply (cancel_epi (proj J M n)).mp
    rw [proj_map,← Category.assoc,proj_map,Category.assoc,Category.assoc,proj_map]

theorem quotientIso_natural (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : Coherent M) (hn : Coherent N) (n : ℕ) (f : M ⟶ N) :
    onQuotient (extendedIdeal J) n (morphism J f) ≫ (quotientIso h hj hn n).hom =
      (quotientIso h hj hm n).hom ≫ morphism J (onQuotient J n f) := by
  apply (cancel_epi (formalProjection J M n)).mp
  rw [← Category.assoc,← Category.assoc,quotientIso_proj,← morphism_comp,proj_map J n f,
    morphism_comp,formalProjection,proj_map,Category.assoc]
  exact congrArg (morphism J f ≫ ·) (quotientIso_proj h hj hn n)

def quotientNatIso (h : IsComplexSpace R) (hj : J.IsCoherent) (n : ℕ) :
    (coherentModules R).ι ⋙ completion J ⋙ finiteStage (extendedIdeal J) n ≅
      (coherentModules R).ι ⋙ finiteStage J n ⋙ completion J :=
  NatIso.ofComponents (fun M => quotientIso h hj (M:=M.obj) M.property n)
    (fun {M N} f => quotientIso_natural h hj M.property N.property n f.hom)

end Powers


end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
