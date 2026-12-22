module

public import ANNSUedaBridge.FormalIVSimultaneous
public import ANNSUedaBridge.FormalIVSteinCompactum

/-! # ANNS IV.2.14. Stein neighbourhoods at order zero suffice for the compact-set hypotheses -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic


open ValueTransport JetStage Oka.Grauert

variable {h : IsFormal R}

theorem simultaneous_neighbourhood
    (a : Near.SteinAround (h.finite 0) (onStage R K 0)) :
    Near.NearOpen K (Simultaneous h) := by
  intro U u
  have w : onStage R K 0 ⊆ ↑(show Opens (stage R 0).space from (thick (ideal R) 0).pre U) :=
    fun _ m => u m
  obtain ⟨V,v,i,s⟩ := a.basis _ w
  refine ⟨upOpen R 0 V,fun z hz => v (show place R 0 z ∈ onStage R K 0 from hz),
    fun z hz => i (show place R 0 z ∈ V from hz),?_⟩
  exact simultaneous (m := 0) h s

theorem all_basis (a : Near.SteinAround (h.finite 0) (onStage R K 0)) :
    HasSteinBasis h K := by
  have k : IsCompact K := (topEquiv R 0).isCompact_image.mp
    ((onStage_image R K 0) ▸ a.compact)
  intro n
  refine ⟨onStage_compact k n,?_⟩
  intro U u
  obtain ⟨V,v,i,w⟩ := simultaneous_neighbourhood (h := h) a (upOpen R n U)
    (fun z hz => u (show place R n z ∈ onStage R K n from hz))
  exact ⟨(thick (ideal R) n).pre V,fun _ hy => v hy,fun z hy => i (show (topEquiv R n).symm z ∈ V from hy),w n⟩

theorem of_zero_stage (a : Near.SteinAround (h.finite 0) (onStage R K 0))
    (s : Frisch.Semianalytic (stage R 0) (onStage R K 0)) : SteinCompactum h K :=
  SteinCompactum.of_signs (all_basis (h := h) a) s

theorem around (k : SteinCompactum h K) : Near.NearOpen K (Simultaneous h) :=
  simultaneous_neighbourhood (h := h) (k.basis 0)

end Compact

end ANNS.ChapterIV.SteinLimit
