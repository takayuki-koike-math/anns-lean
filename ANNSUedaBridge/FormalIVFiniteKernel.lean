module

public import ANNSUedaBridge.FormalIVTraceSurjection
public import ANNSUedaBridge.FormalIVStagePower
public import ANNSUedaBridge.FormalIVNearbyIdeal

/-! # ANNS IV.2.14. Computing the kernel inside a finite analytic space -/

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

open JetStage
variable {m n : ℕ}

theorem fiber_zero (e : m ≤ n) (s : Stage R K n) (x : R.space) (hx : x ∈ K) :
    stageEval m x hx (recut R K e s) = 0 ↔
      finiteStalk R n (place R n x) (stageEval n x hx s) ∈
        (thick (ideal (stage R n)) m).atPoint (place R n x) := by
  rw [thick,power_at]
  exact (finite_power_iff e (place R n x) (stageEval n x hx s)).symm

theorem recut_kernel (h : IsFormal R) (k : IsCompact K) (e : m ≤ n) :
    RingHom.ker (recut R K e) =
      (Near.idealOn (thick (ideal (stage R n)) m) (onStage R K n)).map
        (traceEquiv h k n).symm := by
  rw [Ideal.map_symm]
  refine Ideal.ext fun s => ?_
  rw [RingHom.mem_ker,Ideal.mem_comap,Near.mem_ideal]
  constructor
  · intro u p hp
    let q : (thick (ideal R) n).base := p
    exact (fiber_zero e s q.val hp).mp
      ((congrArg (stageEval m q.val hp) u).trans (map_zero _))
  intro v
  apply stage_ext
  intro x hx
  exact ((fiber_zero e s x hx).mpr (v (place R n x) hx)).trans (map_zero _).symm

theorem recut_kernel_zero (h : IsFormal R) (k : IsCompact K) (n : ℕ) :
    RingHom.ker (recut R K (Nat.zero_le n)) =
      (Near.idealOn (ideal (stage R n)) (onStage R K n)).map (traceEquiv h k n).symm := by
  rw [recut_kernel h k]
  suffices t : Near.idealOn (thick (ideal (stage R n)) 0) (onStage R K n) =
      Near.idealOn (ideal (stage R n)) (onStage R K n) from congrArg _ t
  refine Ideal.ext fun a => ?_
  rw [Near.mem_ideal,Near.mem_ideal]
  simp only [thick,power_at,Nat.zero_add,pow_one]

theorem recut_kernel_power (h : IsFormal R) (k : IsCompact K) (e : m ≤ n)
    (a : Near.idealOn (thick (ideal (stage R n)) m) (onStage R K n) =
      Near.idealOn (ideal (stage R n)) (onStage R K n) ^ (m+1)) :
    RingHom.ker (recut R K e) =
      RingHom.ker (recut R K (Nat.zero_le n)) ^ (m+1) := by
  rw [recut_kernel h k,recut_kernel_zero h k n,a,Ideal.map_pow]

end Compact

end ANNS.ChapterIV.SteinLimit
