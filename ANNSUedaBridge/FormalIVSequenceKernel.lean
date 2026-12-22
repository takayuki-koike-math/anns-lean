module

public import ANNSUedaBridge.FormalIVApproxRelations
public import ANNSUedaBridge.FormalIVAdicClosed
public import ANNSUedaBridge.FormalIVSequenceFinite

/-! # ANNS IV.2.16. The stalk kernel of the row of generators is determined by relations on the common open -/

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

open Division Sequence
variable {T : StageSystem R}

theorem Sequence.equation_read (T : StageSystem R) (n : ℕ)
    (s : I → Coherence.Sec (limit T) U) (b : x ∈ U) (z : I → LocalRing R x) :
    atMap (leg T n) x (equation b s z) = equation b (readRow T n s) z := by
  simp only [equation,linear_apply,vals,map_sum,map_smul,atGerm_map,readRow,read]

namespace QuotientSystem
variable (a : QuotientSystem T)
include a

theorem kernel_le {h : IsFormal R} (u : Compact.Simultaneous h U) (e : Framed (ideal R) U)
    {s : I → Coherence.Sec (limit T) U}
    (g : Spans (term T 0) (readRow T 0 s)) (b : x ∈ U)
    {L : Submodule (LocalRing R x) (I → LocalRing R x)}
    (l : ∀ f : I → Division.Fun R U, linMap s f = 0 → coord b f ∈ L) :
    LinearMap.ker (equation b s) ≤ L := by
  intro z v
  rw [LinearMap.mem_ker] at v
  apply closed_stalk h L
  intro n
  exact a.approximate u e g b l n (by rw [← equation_read,v,map_zero])

end QuotientSystem

end FormalModules

end ANNS.ChapterIV.SteinLimit
