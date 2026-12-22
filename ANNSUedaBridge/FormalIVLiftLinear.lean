module

public import ANNSUedaBridge.FormalIVKilledModule
public import ANNSUedaBridge.FormalIVScalarStages

/-! # ANNS IV.2.16. Solving a finite system of generators on a common Stein open set -/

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

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

open Division

/-- A section of a coherent module killed by a finite power has
global coefficients in any generating family on this open set. -/
theorem solve_killed {h : IsFormal R} (u : Compact.Simultaneous h U)
    (k : Coherent M) (v : Killed M n)
    {s : I → Coherence.Sec M U} (g : Spans M s) (t : Coherence.Sec M U) :
    ∃ a : I → Division.Fun R U, ∑ i, a i • s i = t := by
  let D := thick (ideal R) n
  obtain ⟨b,e⟩ := FormalSpace.OpenTower.solve (R := stage R n) (B := D.pre U)
    (M := onStage M n) (h.finite n) (u n) (stage_coherent h k n)
    (pull_spans D g) (pulled D t)
  choose a p using fun i => scalar_onto u n (b i)
  refine ⟨a,(v.onto U).1 ?_⟩
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
  rw [map_smul,← p i]
  rfl

end FormalModules

end ANNS.ChapterIV.SteinLimit
