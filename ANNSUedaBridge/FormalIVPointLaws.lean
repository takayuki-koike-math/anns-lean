module

public import ANNSUedaBridge.FormalIVLower
public import ANNSUedaBridge.FormalIVSingleton
public import ANNSUedaBridge.FormalIVStageCriteria

/-! # ANNS IV.2.14. The singleton satisfies all finite-stage laws -/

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


theorem single_ker {m n : ℕ} (e : m ≤ n) (x : R.space) :
    RingHom.ker (recut R {x} e) =
      (RingHom.ker (Tower.lower ((ideal R).atPoint x) e)).map (single R n x).symm := by
  rw [Ideal.map_symm]
  apply Ideal.ext
  intro s
  rw [Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker]
  change recut R {x} e s = 0 ↔ Tower.lower _ e (single R n x s) = 0
  rw [← single_recut]
  exact ((single R m x).map_eq_zero_iff).symm

theorem single_onto {m n : ℕ} (e : m ≤ n) (x : R.space) :
    Surjective (recut R {x} e) := by
  intro s
  obtain ⟨z,hz⟩ := lower_onto _ e (single R m x s)
  obtain ⟨u,rfl⟩ := (single R n x).surjective z
  exact ⟨u,(single R m x).injective ((single_recut e x u).trans hz)⟩

theorem single_laws (R : LocRingSpC) (x : R.space) : FiniteLaws R {x} where
  onto _ := single_onto _ x
  kernel := by
    intro i j e
    rw [single_ker e,single_ker (Nat.zero_le j),lower_power _ e,Ideal.map_pow]

theorem single_input (h : IsFormal R) (x : R.space) : FiniteInput R {x} where
  toFiniteLaws := single_laws R x
  noeth := single_noetherian h 0 x
  finite := by
    have := single_noetherian h 1 x
    exact IsNoetherian.noetherian _

theorem single_limit_noetherian (h : IsFormal R) (x : R.space) :
    IsNoetherianRing (B R {x}) :=
  (single_input h x).noetherian

end Compact

end ANNS.ChapterIV.SteinLimit
