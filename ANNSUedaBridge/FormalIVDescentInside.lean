module

public import ANNSUedaBridge.FormalIVPointLaws
public import ANNSUedaBridge.FormalIVInsideLevel

/-! # ANNS IV.2.14–15. Noetherianity without a condition on singleton neighbourhoods -/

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
variable {P : Basis R} (a : P.Inputs)
include a

theorem to_single (h : IsFormal R) (hk : P.good K) (hx : x ∈ interior K) :
    (cut (singleton_subset_iff.mpr (interior_subset hx))).Flat :=
  (single_input h x).flat (a.finite hk) _ (to_single_flat a hk hx)

theorem into_point (h : IsFormal R) (x : R.space) : (P.point h x).Flat := by
  apply (P.germs h x).from_germ
  intro i
  have e : (P.point h x).comp ((P.germs h x).atPoint i) =
      cut (singleton_subset_iff.mpr (interior_subset i.contains)) :=
    RingHom.ext fun s => P.point_comp h i s
  rw [e]
  exact to_single a h i.good i.contains

theorem stalk_of_neighbourhoods (h : IsFormal R) (x : R.space) :
    IsNoetherianRing (LocalRing R x) := by
  let p : (ideal R).base := ⟨x,(support R).ge (mem_univ _)⟩
  let v := (Tower.level ((ideal R).atPoint x) 0).comp (eval x (mem_singleton x))
  have := single_limit_noetherian h x
  have := FormalSpace.jet_local (ideal R) p 0
  have hv : v.comp (P.point h x) = Tower.take ((ideal R).atPoint x) 0 :=
    RingHom.ext fun b => congrArg (Tower.level _ 0) (P.point_eval h b)
  have ht : IsLocalHom (v.comp (P.point h x)) := hv.symm ▸ FormalSpace.take_local (ideal R) p 0
  exact descend (P.point h x) v (into_point a h x)

theorem both (h : IsFormal R) :
    CoherentRing (structureSheaf R) ∧ ∀ x, IsNoetherianRing (LocalRing R x) :=
  ⟨coherent a h,stalk_of_neighbourhoods a h⟩

end Basis
end Compact

end ANNS.ChapterIV.SteinLimit
