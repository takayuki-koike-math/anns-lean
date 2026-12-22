module

public import ANNSUedaBridge.FormalConsequencesClosed
public import ANNSUedaBridge.FormalConsequencesCompletion

/-! # ANNS IV.2.17–19. Coherent quotients and the natural isomorphisms -/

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
namespace FormalSpace

open Completed

open ANNS.ChapterIV.SteinLimit

/-- Closed subspaces of the formal completion, even for a nonradical
defining ideal in the original analytic space. -/
theorem closed_in_completion (h : IsComplexSpace R) (hj : J.IsCoherent)
    {K : DefiningIdeal (object J)} (hk : K.IsCoherent) :
    Intrinsic.IsFormal K.object :=
  proposition_2_17 (formal h hj) hk

/-- IV.2.19, including naturality of both isomorphisms and their compatibility
with the maps of the inverse system, expressed in the categories in the text. -/
theorem proposition_2_19_natural (h : IsComplexSpace R) (hj : J.IsCoherent)
    {M : Sh R} (hm : Coherent M) :
    CompletionFormulas J M ∧ Coherent (sheaf J M) ∧
    Nonempty ((coherentModules R).ι ⋙ pull J ≅
      coherentCompletion h hj ⋙ (coherentModules (object J)).ι) ∧
    (∀ n : ℕ, Nonempty ((coherentModules R).ι ⋙ completion J ⋙
      Powers.finiteStage (extendedIdeal J) n ≅
      (coherentModules R).ι ⋙ Powers.finiteStage J n ⋙ completion J)) ∧
    Nonempty (Powers.stages (extendedIdeal J) (sheaf J M) ⋙ additive (object J) ≅
      Powers.inverseSystem J M) ∧
    (∀ n : ℕ, restrictionMap J M ≫ (additive (object J)).map (Powers.formalProjection J M n) ≫
      (Powers.finiteNatIso h hj hm).hom.app (op n) =
      (invImage J).map ((additive R).map (Powers.proj J M n))) ∧
    Nonempty (Limits.IsLimit (Powers.quotientCone J M)) ∧ ExactFunctor (pull J) :=
  ⟨proposition_2_19_core h hj hm, coherent_completion h hj hm, ⟨coherentTensorIso h hj⟩,
    fun n => ⟨Powers.quotientNatIso h hj n⟩, ⟨Powers.finiteNatIso h hj hm⟩,
    Powers.finiteIso_restrict h hj hm, ⟨Powers.quotientLimit h hj hm⟩, pull_exact h hj⟩

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
