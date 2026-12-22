module

public import ANNSUedaBridge.FormalIVStageRings
public import ANNSUedaBridge.FormalIVInterior
public import ANNSUedaBridge.FormalIVJetStalk

/-! # ANNS IV.2.14. Evaluation over a singleton without a compact finiteness input -/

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


def single (R : LocRingSpC) (n : ℕ) (x : R.space) :
    Stage R {x} n ≃+* Tower.Jet ((ideal R).atPoint x) n := by
  apply RingEquiv.ofBijective (stageEval n x (mem_singleton x))
  constructor
  · intro s t h
    apply stage_ext
    intro y hy
    obtain rfl := mem_singleton_iff.mp hy
    exact h
  · intro z
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨V,hv,s,rfl⟩ := R.space.presheaf.exists_germ_eq u
    exact ⟨truncate R {x} n (toCompact (singleton_subset_iff.mpr hv) s),rfl⟩

theorem single_apply (n : ℕ) (x : R.space) (s : Stage R {x} n) :
    single R n x s = stageEval n x (mem_singleton x) s := rfl

theorem single_recut {m n : ℕ} (e : m ≤ n) (x : R.space) (s : Stage R {x} n) :
    single R m x (recut R {x} e s) =
      Tower.lower ((ideal R).atPoint x) e (single R n x s) := rfl

theorem single_noetherian (h : IsFormal R) (n : ℕ) (x : R.space) :
    IsNoetherianRing (Stage R {x} n) := by
  have := jet_noetherian h n x
  exact isNoetherianRing_of_ringEquiv _ (single R n x).symm

end Compact

end ANNS.ChapterIV.SteinLimit
