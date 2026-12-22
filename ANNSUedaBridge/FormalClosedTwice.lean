module

public import ANNSUedaBridge.FormalClosedModule

/-! # ANNS IV.2.17. Composition of closed immersions and restriction of scalars -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

variable (f : S ⟶ R) (g : T ⟶ S)

theorem comp_closed (hf : ClosedEmbedding.Presentation f)
    (hg : ClosedEmbedding.Presentation g) : ClosedEmbedding.Presentation (g ≫ f) := by
  apply ClosedCriterion.presentation
  · exact hf.closed.comp hg.closed
  intro p
  rw [LocRingSpC.comp_stalk]
  exact (ClosedEmbedding.surjective hg p).comp
    (ClosedEmbedding.surjective hf (g.val.base p))

def again : direct f ⟶ direct (g ≫ f) where
  val := {
    app U := ModuleCat.ofHom (X:=(direct f).val.obj U) (Y:=(direct (g ≫ f)).val.obj U)
      { toFun := g.val.c.app (op ((Opens.map f.val.base).obj U.unop))
        map_add' := map_add _
        map_smul' := by
          intro a b
          have h := map_mul (g.val.c.app (op ((Opens.map f.val.base).obj U.unop))).hom
          exact h (f.val.c.app U a) b }
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact fun s => ConcreteCategory.congr_hom
        (g.val.c.naturality ((Opens.map f.val.base).map i.unop).op) s }

theorem again_comp : restrictScalars f ≫ again f g = restrictScalars (g ≫ f) := by
  apply SheafOfModules.hom_ext
  ext U
  rfl

theorem again_epi (hf : ClosedEmbedding.Presentation f)
    (hg : ClosedEmbedding.Presentation g) : Epi (again f g) := by
  have e : Epi (restrictScalars f ≫ again f g) := by
    rw [again_comp]
    exact restrict_epi (comp_closed f g hf hg)
  exact epi_of_epi (restrictScalars f) _

theorem again_read (x : R.space) (z : LocalRing R x) :
    atMap (again f g) x (readStalk f x z) = readStalk (g ≫ f) x z := by
  obtain ⟨B,b,s,rfl⟩ := R.space.presheaf.exists_germ_eq z
  exact (congrArg (atMap (again f g) x) (read_germ f b s)).trans <|
    (atGerm_map (again f g) b _).trans (read_germ (g ≫ f) b s).symm

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
