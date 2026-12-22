module

public import ANNSUedaBridge.FormalIVSmallReduced
public import ANNSUedaBridge.FormalIVBasisFromZero

/-! # ANNS IV.2.14. Existence of arbitrarily small Stein compact neighbourhoods -/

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


open JetStage

theorem has_compact_basis (h : IsFormal R) : HasCompactBasis h := by
  intro x U u
  let e := topEquiv R 0
  let V : Opens (stage R 0).space := (thick (ideal R) 0).pre U
  obtain ⟨L,l,s,d,w⟩ := Frisch.small_reduced (h.finite 0) (Intrinsic.reduced R)
    (U := V) (x := e x) u
  let K : Set R.space := e ⁻¹' L
  have t : onStage R K 0 = L := by
    rw [onStage_image]
    exact Set.image_preimage_eq _ e.surjective
  have a : SteinCompactum h K := by
    apply of_zero_stage (h := h)
    · rwa [t]
    · rwa [t]
  have k : K ∈ 𝓝 x := e.continuous.continuousAt (mem_interior_iff_mem_nhds.mp d)
  exact ⟨K,a,mem_interior_iff_mem_nhds.mpr k,fun _ m => w m⟩

/-- The indexing predicate uses *all* Stein compacta, with no choice
of a distinguished exhaustion or a countability hypothesis on the index. -/
def allStein (h : IsFormal R) : Basis R := compactBasis (has_compact_basis h)

theorem small (h : IsFormal R) (u : x ∈ U) :
    ∃ K, SteinCompactum h K ∧ x ∈ interior K ∧ K ⊆ (U : Set R.space) :=
  has_compact_basis h u

theorem inputs (h : IsFormal R) : (allStein h).Inputs :=
  compact_inputs (has_compact_basis h)

end Compact

end ANNS.ChapterIV.SteinLimit
