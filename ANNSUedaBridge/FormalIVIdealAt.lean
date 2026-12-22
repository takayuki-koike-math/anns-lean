module

public import ANNSUedaBridge.FormalIVFirstProjection
public import ANNSUedaBridge.FormalIVCoherentStalks

/-! # ANNS IV.2.16. Recovering the intrinsic ideal on the interior of a Stein compactum -/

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

/-- The common generators can be chosen before taking the stalk. -/
theorem SteinCompactum.defining_at (k : SteinCompactum h K) (u : x ∈ interior K) :
    (defining R K).map (atPoint h u) = (ideal R).atPoint x := by
  let : IsNoetherianRing (LocalRing R x) := (proposition_2_15 h).2 x
  let D := thick (ideal R) 1
  let p := place R 1 x
  have z : (ideal R).atPoint x ≠ ⊤ := (support R).ge (mem_univ x)
  apply first_order_ideal (A := LocalRing R x) (D.germRestrict p) (D.germRestrict_surjective p) _ _ z
  · exact (D.germRestrict_ker p).trans (power_at (ideal R) (1+1) p.val)
  exact k.basis.image_at u 1

theorem SteinCompactum.defining_power_at (k : SteinCompactum h K)
    (u : x ∈ interior K) (n : ℕ) :
    ((defining R K)^n).map (atPoint h u) = (ideal R).atPoint x ^ n := by
  rw [Ideal.map_pow,k.defining_at u]

end Compact

end ANNS.ChapterIV.SteinLimit
