module

public import ANNSUedaBridge.FormalTensorStructure
public import ANNSUedaBridge.FormalTensorFunctors

/-! # ANNS IV.2.19. Completion of coherent analytic sheaves, ANNS v1.2 pp.615–616 -/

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

/-- Clauses of IV.2.19 proved directly for the completed module. The
comparison is the canonical natural transformation, and each quotient
identification commutes with the projection to that level. -/
def CompletionFormulas (J : DefiningIdeal R) (M : Sh R) : Prop :=
  (∀ S : ShortComplex (Sh R), S.ShortExact → Coherent S.X₁ → Coherent S.X₂ →
    Coherent S.X₃ → (S.map (completion J)).ShortExact) ∧
  IsIso ((Completed.comparison J).app M) ∧
  Division.LocallyPresented (R:=object J) (sheaf J M) ∧
  (∀ n : ℕ, ∃ e : Powers.formalQuotient J M n ≅ sheaf J (Powers.quotient J M n),
    Powers.formalProjection J M n ≫ e.hom = morphism J (Powers.proj J M n)) ∧
  (∀ n : ℕ, Nonempty ((additive (object J)).obj (Powers.formalQuotient J M n) ≅
    (invImage J).obj ((additive R).obj (Powers.quotient J M n)))) ∧
  ∀ p : J.base, ((inclusionMap J).val.stalkMap p).hom.Flat

theorem proposition_2_19_core (h : IsComplexSpace R) (hj : J.IsCoherent)
    {M : Sh R} (hm : Coherent M) : CompletionFormulas J M :=
  ⟨fun _ => Completed.shortExact h hj,tensor_isIso h hj hm,locally_presented h hj hm,
    fun n => ⟨Powers.quotientIso h hj hm n,Powers.quotientIso_proj h hj hm n⟩,
    fun n => ⟨Powers.finiteIso h hj hm n⟩,flat_stalk h hj⟩

/-- IV.2.19 with all conclusions. Only the coherence of the completed module
uses structural coherence from IV.2.15, made explicit here. -/
theorem proposition_2_19_of_coherentRing (h : IsComplexSpace R) (hj : J.IsCoherent)
    {M : Sh R} (hm : Coherent M)
    (hs : CoherentRing (ComplexGeometry.structureSheaf (object J))) :
    CompletionFormulas J M ∧ Coherent (sheaf J M) :=
  ⟨proposition_2_19_core h hj hm,Completed.coherent h hj hm hs⟩

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology