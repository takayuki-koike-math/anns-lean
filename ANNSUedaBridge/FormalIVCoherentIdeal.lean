module

public import ANNSUedaBridge.FormalIVIdealAt

/-! # ANNS IV.2.16. Coherence of the intrinsic defining ideal and its powers -/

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
variable {h : IsFormal R}

theorem ideal_finite (h : IsFormal R) (n : ℕ) :
    LocallyFinitelyGenerated (powerIdeal (ideal R) n).asModule := by
  apply (DefiningIdeal.finite_iff _).mpr
  intro x
  obtain ⟨K,k,u,_⟩ := small h (x := x) (U := ⊤) trivial
  have := k.noetherian
  obtain ⟨r,s,e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (defining R K ^ n))
  refine ⟨insideOpen K,u,r,(toOpen h (U := insideOpen K) interior_subset) ∘ s,?_⟩
  intro y hy
  have t := k.defining_power_at (x := y) hy n
  have d : Ideal.span (range s) = defining R K ^ n := e
  rw [← d,Ideal.map_span,← range_comp] at t
  rw [power_at]
  exact t.symm

theorem ideal_coherent (h : IsFormal R) : (ideal R).IsCoherent := by
  have w : LocallyFinitelyGenerated (ideal R).asModule := by
    apply (DefiningIdeal.finite_iff _).mpr
    intro x
    obtain ⟨U,u,r,s,g⟩ := (DefiningIdeal.finite_iff _).mp (ideal_finite h 1) x
    refine ⟨U,u,r,s,fun y hy => ?_⟩
    simpa only [power_at,pow_one] using g y hy
  exact (proposition_2_15 h).1.sub (ideal R).sub.ι w

theorem powers_coherent (h : IsFormal R) (n : ℕ) :
    (powerIdeal (ideal R) n).IsCoherent :=
  (proposition_2_15 h).1.sub (powerIdeal (ideal R) n).sub.ι (ideal_finite h n)

end Compact

end ANNS.ChapterIV.SteinLimit
