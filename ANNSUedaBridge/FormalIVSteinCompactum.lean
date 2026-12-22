module

public import ANNSUedaBridge.FormalIVSemianalytic
public import ANNSUedaBridge.FormalIVFlatCompact

/-! # ANNS IV.2.14. The section ring and all restrictions of Stein compacta -/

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


/-- ANNS, p.611. The sets on the stages are transported along the
canonical homeomorphisms with the support of the formal space. -/
structure SteinCompactum (h : IsFormal R) (K : Set R.space) : Prop where
  basis : HasSteinBasis h K
  semi : Frisch.LocalSystems (stage R 0) (onStage R K 0)

variable {h : IsFormal R}

namespace SteinCompactum

theorem of_signs (a : HasSteinBasis h K)
    (e : Frisch.Semianalytic (stage R 0) (onStage R K 0)) : SteinCompactum h K := by
  let _ := (h.finite 0).hausdorff
  exact ⟨a,e.localSystems (h.finite 0) (a 0).compact.isClosed⟩

variable (k : SteinCompactum h K) (l : SteinCompactum h L)
include k

theorem compact : IsCompact K := k.basis.compact

theorem zero : IsNoetherianRing (Traces R K 0) :=
  k.semi.finite (k.basis 0)

theorem finite : FiniteInput R K := k.basis.input k.zero

theorem noetherian : IsNoetherianRing (B R K) := k.finite.noetherian

theorem adic :
    IsAdicComplete (defining R K) (B R K) ∧
    ∀ n : ℕ, ∃ e : B R K ⧸ defining R K ^ (n+1) ≃+* Gamma R K n,
      ∀ s : B R K, e (Ideal.Quotient.mk _ s) = project h k.compact n s :=
  k.basis.adic

theorem kernel : defining R K = RingHom.ker (project h k.compact 0) :=
  defining_eq h k.compact

include l in
theorem flat (i : K ⊆ L) : (cut i).Flat :=
  k.basis.flat l.basis k.zero l.zero i

end SteinCompactum

/-- Availability of arbitrarily small Stein compact neighbourhoods. -/
def HasCompactBasis (h : IsFormal R) : Prop :=
  ∀ ⦃x : R.space⦄ ⦃U : Opens R.space⦄, x ∈ U →
    ∃ K, SteinCompactum h K ∧ x ∈ interior K ∧ K ⊆ (U : Set R.space)

def compactBasis (a : HasCompactBasis h) : Basis R :=
  ⟨SteinCompactum h,fun {_ _} u => a u⟩

theorem compact_inputs (a : HasCompactBasis h) : (compactBasis a).Inputs where
  finite k := SteinCompactum.finite k
  restriction k l := (SteinCompactum.basis k).stages (SteinCompactum.basis l)

theorem descent (a : HasCompactBasis h) :
    CoherentRing (structureSheaf R) ∧ ∀ x, IsNoetherianRing (LocalRing R x) :=
  Basis.both (compact_inputs a) h

end Compact

end ANNS.ChapterIV.SteinLimit
