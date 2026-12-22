module

public import ANNSUedaBridge.FiniteJetStalkLimit

/-! # ANNS IV.2.4. The exact condition for commuting stalks with the limit of jets -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace JetStage


open CategoryTheory.Limits

open TopCat.Presheaf

theorem preserves_iff (J : DefiningIdeal R) (p : C) :
    PreservesLimit (diagram J C) (stalks (R:=R) p) ↔ Bijective (Model.value J p).hom := by
  have a : Bijective (Model.value J p).hom ↔ IsIso ((ringLimit J p).lift (imageCone J p)) := by
    rw [comparison]
    exact (ConcreteCategory.isIso_iff_bijective _).symm
  rw [a]
  constructor
  · intro h
    let i : IsLimit (imageCone J p) := isLimitOfPreserves (stalks (R:=R) p) (isLimit J C)
    exact (i.conePointUniqueUpToIso (ringLimit J p)).isIso_hom
  · intro h
    exact preservesLimit_of_preserves_limit_cone (isLimit J C)
      ((ringLimit J p).ofPointIso (t:=imageCone J p))

theorem preserves_isolated (J : DefiningIdeal R) (p : C) (u : IsOpen ({p} : Set C)) :
    PreservesLimit (diagram J C) (stalks (R:=R) p) :=
  (preserves_iff J p).mpr ⟨Model.isolated_injective J u,Model.isolated_surjective J u⟩

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
