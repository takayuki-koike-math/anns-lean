import ANNSUedaBridge.FormalSpaceCofinal

open Set TopologicalSpace CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change FormalPrinciple.Change.Tower
open scoped Classical
noncomputable section


open JetStage CategoryTheory.Limits

open FormalSpace
open Filter Topology
section
variable {R : LocRingSpC} (J : DefiningIdeal R) (h : IsComplexSpace R) (hj : J.IsCoherent)
  (p : J.base) (n : ℕ)
example : Intrinsic.IsFormal R := Intrinsic.example_2_9 h
example : Intrinsic.embed.FullyFaithful := Intrinsic.fullyFaithful
example : Intrinsic.thicken 0 ⟶ Intrinsic.thicken n := Intrinsic.transition (Nat.zero_le _)
example : Reduced (Intrinsic.stage R 0) := Intrinsic.reduced R
example : IsIso (naturalComparison (Intrinsic.ideal R)) :=
  ((Intrinsic.sheaf_criterion R).mp (Intrinsic.example_2_9 h)).2
example : Function.Injective ((inclusionMap J).val.stalkMap p) := inclusion_injective J h p
example : ClosedEmbedding.Presentation (projectMap J n) := projectMap_closed J n
example : projectMap J n ≫ inclusionMap J = (thick J n).inclusionMap := projectMap_over J n
example : vanishingIdeal J p = (RingHom.ker (reduction J p n)).radical :=
  intrinsic_radical J h hj p n
example : ∃ m : ℕ, ∀ᶠ q in 𝓝 p, (vanishingIdeal J q)^(m+1) ≤ RingHom.ker (reduction J q n) :=
  intrinsic_near h hj p n
example (r : (J.atPoint p.val).IsRadical) : vanishingIdeal J p = RingHom.ker (reduction J p 0) :=
  intrinsic_eq_ker h hj p r
end

#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.proper
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.separated
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.entry_injective
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.jet_nontrivial
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.jet_local
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.take_local
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.unit_up
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.unit_sections
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.unit_truncation
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.inverse_truncations
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.isUnit_iff
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.atStalk_unit
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.local_atStalk
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.Stalk
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.reduction
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.reduction_formula
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.reduction_entry
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.reduction_onto
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.local_reduction
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.local_stalk
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.entry_local
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.space
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.direct
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.ambientHom
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.ambient
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.ambient_stalk
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.map
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.stalkMap
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.scalar
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.residue_eq
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.residue_analytic
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.residue_surj
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.object
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.inclusionMap
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.inclusion_base
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.inclusion_stalk
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.inclusion_injective
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.fullCenter
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.isIso_criterion
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.nil_level
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.detects_germs
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.entry_surjective
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.nilpotent_near
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.full_iso
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.ideal
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.sections
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.radical
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.support
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.stage
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.support_stage
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.reduced
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.IsFormal
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.criterion
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.coherent
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.example_2_9
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.pulls_power
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.pulls_id
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.pulls_comp
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.jetMap
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.jetMap_over
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.jetMap_id
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.jetMap_comp
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.jetMap_natural
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.formalSpaces
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.FCS
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.forgetful
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.definition_2_11
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.embed
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.fullyFaithful
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.preserve
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.thicken
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.transition
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.immersion
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.comparison
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.comparison_criterion
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.naturalComparison
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.comparison_projection
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.comparison_iso_iff
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.sheaf_criterion
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.center
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.centerPre
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.cut
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.project
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.project_analytic
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.reduceMorphism
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.reduceMap
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.finite_germ
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.project_germ
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.project_stalk
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.project_local
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.projectLRS
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.projectMap
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.projectMap_stalk
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.projectMap_onto
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.projectMap_closed
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.projectMap_ker
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.pull_heq
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.maps_equal
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.projectMap_over
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.lower_reduction
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.vanish_range
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.same_projection
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.vanishingIdeal
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.entry_vanishing
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.square
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.vanish_homeo
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Intrinsic.intrinsic_ker
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.projectMap_compatible
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.cocone
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.projectMap_inducing
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.projectMap_cover
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.intrinsic_projection
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.intrinsic_radical
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.at_intrinsic
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.image_intrinsic
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.map_eq_bot_iff
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.intrinsic_power
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.intrinsic_of_radical
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.intrinsic_eq_ker
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.FormalSpace.intrinsic_near
