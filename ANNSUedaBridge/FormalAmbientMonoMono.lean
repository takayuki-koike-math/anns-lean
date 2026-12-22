module

public import ANNSUedaBridge.FormalAmbientMonoFinite

/-! # ANNS IV.2.23. Monomorphism of the completion in the category of formal complex spaces -/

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

open scoped Classical
namespace FormalPrinciple.Change.FormalSpace.Support

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence LocRingSpC
open JetStage Tower

variable {R S T : LocRingSpC} {J D : DefiningIdeal R}
    {m n : ℕ}

variable (r : IsComplexSpace R) (hj : J.IsCoherent)

include r hj in
/-- The source is formal. Each of its intrinsic stages is a nilpotent
test space, and the canonical map from their colimit is an isomorphism. -/
theorem cancel_over (hs : Intrinsic.IsFormal S) {u v : S ⟶ object J}
    (e : u ≫ inclusionMap J = v ≫ inclusionMap J) : u = v := by
  have := hs.complete
  apply (cancel_epi (inclusionMap (Intrinsic.ideal S))).mp
  apply Colimit.hom_ext
  intro n
  rw [← Category.assoc,projectMap_over,← Category.assoc,projectMap_over]
  exact finite_cancel r hj (kills_stage u n) (kills_stage v n) (by
    rw [Category.assoc,Category.assoc,e])

/-- The ambient morphism is monic in (FCS). -/
theorem inclusion_mono : Mono (inclusion r hj) := by
  constructor
  intro Z u v t
  exact Intrinsic.forgetful.map_injective
    (cancel_over r hj Z.property (u:=u.hom) (v:=v.hom)
      (congrArg Intrinsic.forgetful.map t))

variable (hd : D.IsCoherent) (e : J.support = D.support)

theorem over_unique (u : object J ⟶ object D)
    (t : u ≫ inclusionMap D = inclusionMap J) : u = (iso r hj hd e).hom :=
  cancel_over r hd (formal r hj) (t.trans (hom_over r hj hd e).symm)

theorem over_unique_iff (u : object J ⟶ object D) :
    u = (iso r hj hd e).hom ↔ u ≫ inclusionMap D = inclusionMap J :=
  ⟨fun t => t.symm ▸ hom_over r hj hd e,over_unique r hj hd e u⟩

end FormalPrinciple.Change.FormalSpace.Support
end
end ANNS.ChapterIV.JetTopology
