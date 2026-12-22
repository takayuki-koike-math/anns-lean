module

public import ANNSUedaBridge.FormalIVPoint
public import ANNSUedaBridge.FormalIVMatrix
public import ANNSUedaBridge.FormalIVStageCriteria

/-! # ANNS IV.2.14–15. Passing from finite compact sections to the intrinsic structure sheaf -/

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

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic

namespace Basis
variable (P : Basis R)

/-- Hypotheses confined to the *finite* analytic neighbourhoods. -/
structure Inputs : Prop where
  finite : ∀ {K : Set R.space}, P.good K → FiniteInput R K
  restriction : ∀ {K L : Set R.space}, P.good K → P.good L → ∀ i : K ⊆ L,
    ∀ n, (stageCut i n).Flat

variable {P} (a : P.Inputs)

include a in
theorem restriction {K L : Set R.space} (hk : P.good K) (hl : P.good L) (i : K ⊆ L) :
    (cut i).Flat :=
  (a.finite hk).flat (a.finite hl) i (a.restriction hk hl i)

include a in
theorem germ_flat (h : IsFormal R) (hk : P.good K) (hx : x ∈ interior K) :
    (atPoint h hx).Flat :=
  P.flat_inside h hx hk (fun {_} hl i => restriction a hl hk i)

include a in
theorem coherent (h : IsFormal R) : CoherentRing (structureSheaf R) := by
  apply QuotientCoherence.of_local
  intro U n s x hx
  obtain ⟨K,hk,hi,sub⟩ := P.small hx
  exact relation_on h sub (a.finite hk).noetherian hi (fun _ y => germ_flat a h hk y) s

include a in
theorem stalk_noetherian (h : IsFormal R) (hpt : P.good {x}) :
    IsNoetherianRing (LocalRing R x) :=
  P.noetherian_stalk h (a.finite hpt).noetherian
    (fun {_} hl i => restriction a hpt hl i)

include a in
theorem structure_sheaf (h : IsFormal R) (points : ∀ x, P.good {x}) :
    CoherentRing (structureSheaf R) ∧ ∀ x, IsNoetherianRing (LocalRing R x) :=
  ⟨coherent a h,fun x => stalk_noetherian a h (points x)⟩

end Basis
end Compact

end ANNS.ChapterIV.SteinLimit
