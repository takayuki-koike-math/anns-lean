module

public import ANNSUedaBridge.FormalIVCoherentStalks
public import ANNSUedaBridge.FormalIVCompactRules

/-! # ANNS IV.2.14–15. Stein compacta, coherence and Noetherian stalks on a formal complex space -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false


open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

open ANNS.ChapterIV.SteinLimit.Compact Intrinsic
variable {R : LocRingSpC}
/-- All compact-set conclusions of IV.2.14, with the canonical maps.
The gamma rings use the inverse image sheaf on the compact subset. -/
structure CompactRings (h : IsFormal R) : Prop where
  neighbourhoods : HasCompactBasis h
  limit : ∀ {K} (k : SteinCompactum h K), LimitRule k
  ideal : ∀ {K} (k : SteinCompactum h K), KernelRule k
  noetherian : ∀ {K}, SteinCompactum h K → NoetherianRule R K
  complete : ∀ {K}, SteinCompactum h K → CompleteRule R K
  quotient : ∀ {K} (k : SteinCompactum h K), QuotientRule k
  restriction : ∀ {K L}, SteinCompactum h K → SteinCompactum h L → FlatCutRule R K L
  stalk : ∀ x : R.space, StalkRule h x
  flat : ∀ {K}, SteinCompactum h K → FlatStalkRule h K

/-- IV.2.14. No auxiliary analytic inputs. -/
theorem lemma_2_14 (h : IsFormal R) : CompactRings h where
  neighbourhoods := has_compact_basis h
  limit k := inverse_limit k
  ideal := kernel_rule
  noetherian := noetherian_rule
  complete := complete_rule
  quotient := quotient_rule
  restriction := cut_rule
  stalk := direct_limit h
  flat := flat_rule

end ANNS.ChapterIV.SteinLimit
