module

public import ANNSUedaBridge.FormalIVLevelGerms
public import ANNSUedaBridge.FormalIVFromStages
public import ANNSUedaBridge.FormalIVSingleton

/-! # ANNS IV.2.14. Restriction from a neighbourhood to its point at finite order -/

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

theorem level_flat (hk : P.good K) (hx : x ∈ interior K) (n : ℕ) :
    (stageEval n x (interior_subset hx)).Flat := by
  let i : P.Index x := ⟨K,hk,hx⟩
  apply (P.levelGerms x n).to_germ i
  intro j le
  exact a.restriction j.good hk ((P.index_le i j).mp le) n

theorem to_single_flat (hk : P.good K) (hx : x ∈ interior K) (n : ℕ) :
    (stageCut (singleton_subset_iff.mpr (interior_subset hx)) n).Flat := by
  let e := single R n x
  have p : e.symm.toRingHom.Flat := RingHom.Flat.of_bijective e.symm.bijective
  have he : (e.symm.toRingHom.comp (stageEval n x (interior_subset hx))) =
      stageCut (singleton_subset_iff.mpr (interior_subset hx)) n := by
    apply RingHom.ext
    intro s
    exact e.symm_apply_eq.mpr rfl
  rw [← he]
  exact (level_flat a hk hx n).comp p

end Basis
end Compact

end ANNS.ChapterIV.SteinLimit
