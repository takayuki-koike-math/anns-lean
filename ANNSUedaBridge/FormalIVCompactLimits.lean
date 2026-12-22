module

public import ANNSUedaBridge.FormalIVSmallCompact

/-! # ANNS IV.2.14. Canonical descriptions of the two limits -/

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

open ANNS.ChapterIV.SteinLimit.Compact Intrinsic
variable {R : LocRingSpC}

def LimitRule {h : IsFormal R} {K : Set R.space} (k : SteinCompactum h K) : Prop :=
  ∀ {A : Type} [CommRing A] (f : ∀ n, A →+* Gamma R K n),
    (∀ {i j} (u : i ≤ j) a, gammaLower h k.compact u (f j a) = f i a) →
      ∃! g : A →+* B R K, ∀ n, (project h k.compact n).comp g = f n

theorem inverse_limit {h : IsFormal R} {K : Set R.space} (k : SteinCompactum h K) :
    LimitRule k :=
  fun {_ _} f => project_universal h k.compact f

def StalkRule (h : IsFormal R) (x : R.space) : Prop :=
  ∃ e : Ring.DirectLimit ((allStein h).Rings x) ((allStein h).diagram x).maps ≃+* LocalRing R x,
    ∀ i : (allStein h).Index x, ∀ s : (allStein h).Rings x i,
      e (Ring.DirectLimit.of ((allStein h).Rings x) ((allStein h).diagram x).maps i s) =
        atPoint h i.contains s

theorem direct_limit (h : IsFormal R) (x : R.space) : StalkRule h x :=
  ⟨(allStein h).stalkEquiv h x,fun i s => (allStein h).stalkEquiv_of h i s⟩

end ANNS.ChapterIV.SteinLimit
