module

public import ANNS.ChapterIII.ClosedStalkCriterion
public import ANNS.ChapterIII.PullDivisorFrame
public import ANNS.ChapterII.StalkHomScalars
public import ANNSUedaBridge.FormalTensorScalar
public import ANNSUedaBridge.FormalTensorCokernel

/-! # ANNS IV.2.17. A closed immersion as a cyclic module on the ambient space -/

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

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

abbrev direct (f : S ⟶ R) : Sh R := (Modules.direct (ringed f)).obj (scalars S)

/-- The O_X-linear map from O_X to the direct image of O_Y. -/
def restrictScalars (f : S ⟶ R) : scalars R ⟶ direct f where
  val := {
    app U := ModuleCat.ofHom (X:=(scalars R).val.obj U) (Y:=(direct f).val.obj U)
      { toFun := f.val.c.app U
        map_add' := map_add _
        map_smul' := by
          intro a b
          have k := map_mul (f.val.c.app U).hom
          exact k a b }
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact fun s => ConcreteCategory.congr_hom (f.val.c.naturality i) s }

abbrev readStalk (f : S ⟶ R) (x : R.space) : LocalRing R x →ₗ[LocalRing R x] At (direct f) x :=
  (atMap (restrictScalars f) x).comp (StalkHom.fromRing (X:=R.space.toRingedSpace) x)

theorem read_germ (f : S ⟶ R) (b : x ∈ B) (s : Ringed.Sections R.space B) :
    readStalk f x (germAt R b s) = atGerm (direct f) b (f.val.c.app (op B) s) := by
  exact (congrArg (atMap (restrictScalars f) x) (StalkHom.fromRing_germ
    (X:=R.space.toRingedSpace) b s)).trans (atGerm_map (restrictScalars f) b s)

theorem read_onto {f : S ⟶ R} (h : ClosedEmbedding.Presentation f) (x : R.space) :
    Surjective (readStalk f x) := by
  intro z
  obtain ⟨B,_,b,s,rfl⟩ := atGerm_exists (direct f) (show x ∈ (⊤ : Opens R.space) from trivial) z
  obtain ⟨A,i,a,t,e⟩ := h.lifts B s x b
  refine ⟨germAt R a t,?_⟩
  rw [read_germ f a t]
  exact (congrArg (atGerm (direct f) a) e).trans (atGerm_cut i a s)

theorem restrict_epi {f : S ⟶ R} (h : ClosedEmbedding.Presentation f) :
    Epi (restrictScalars f) := by
  apply (TensorStalk.epi_iff (X:=R.space.toRingedSpace) _).mpr
  exact fun x => Surjective.of_comp (read_onto h x)

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
