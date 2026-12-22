module

public import ANNSUedaBridge.FormalIVRowSection
public import ANNSUedaBridge.FormalIVSteinQuotient
public import ANNSUedaBridge.FormalIVDescentInside

/-! # ANNS IV.2.14–15. Flat restriction through the tower, and reduction to finiteness at order zero -/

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


variable {h : IsFormal R}

namespace HasSteinBasis
variable (a : HasSteinBasis h K) (b : HasSteinBasis h L)

include a b in
theorem stages (i : K ⊆ L) (n : ℕ) : (stageCut i n).Flat :=
  stage_flat h a.compact b.compact i n ((a n).flat (b n) (onStage_mono i n))

theorem gamma (i : K ⊆ L) (n : ℕ) : (gammaCut h a.compact b.compact i n).Flat := by
  have l : (gammaEquiv h b.compact n).symm.toRingHom.Flat :=
    RingHom.Flat.of_bijective (gammaEquiv h b.compact n).symm.bijective
  have k : (gammaEquiv h a.compact n).toRingHom.Flat :=
    RingHom.Flat.of_bijective (gammaEquiv h a.compact n).bijective
  exact (l.comp (a.stages b i n)).comp k

include a b in
theorem flat (k : IsNoetherianRing (Traces R K 0)) (l : IsNoetherianRing (Traces R L 0))
    (i : K ⊆ L) : (cut i).Flat :=
  (a.input k).flat (b.input l) i (a.stages b i)
end HasSteinBasis

namespace Basis
variable (P : Basis R)
variable (st : ∀ {K}, P.good K → HasSteinBasis h K)
variable (noeth : ∀ {K}, P.good K → IsNoetherianRing (Traces R K 0))

include st noeth

theorem analytic_inputs : P.Inputs where
  finite k := (st k).input (noeth k)
  restriction k l := (st k).stages (st l)

theorem analytic_germ (k : P.good K) (u : x ∈ interior K) : (atPoint h u).Flat :=
  germ_flat (P.analytic_inputs st noeth) h k u

theorem analytic_descent :
    CoherentRing (structureSheaf R) ∧ ∀ x, IsNoetherianRing (LocalRing R x) :=
  both (P.analytic_inputs st noeth) h

end Basis
end Compact

end ANNS.ChapterIV.SteinLimit
