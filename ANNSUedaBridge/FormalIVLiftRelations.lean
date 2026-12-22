module

public import ANNSUedaBridge.FormalIVSequenceRealize

/-! # ANNS IV.2.16. Lifting all the coefficients of an analytic relation to the formal open -/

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

namespace QuotientSystem
variable {h : IsFormal R} (a : QuotientSystem T) {s : I → Coherence.Sec (limit T) U}

include a

theorem lift_relation (u : Compact.Simultaneous h U) (e : Framed (ideal R) U)
    (g : Spans (term T 0) (readRow T 0 s))
    (r : I → Division.Fun (stage R n) ((thick (ideal R) n).pre U))
    (p : linMap (pullRow (thick (ideal R) n) (readRow T n s)) r = 0) :
    ∃ f : I → Division.Fun R U, linMap s f = 0 ∧
      ∀ i, (thick (ideal R) n).restriction U (f i) = r i := by
  choose c d using fun i => scalar_onto u n (r i)
  have k : linMap (readRow T n s) c = 0 := by
    apply ((a.killed n).onto U).1
    rw [map_zero,linear_apply,map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) p
    rw [map_smul,← d i]
    rfl
  obtain ⟨f,b,l⟩ := a.relation u e g c k
  exact ⟨f,b,fun i => (l i).trans (d i)⟩

omit [Fintype J] in
theorem lift_relations (u : Compact.Simultaneous h U) (e : Framed (ideal R) U)
    (g : Spans (term T 0) (readRow T 0 s))
    (r : J → I → Division.Fun (stage R n) ((thick (ideal R) n).pre U))
    (p : ∀ j, linMap (pullRow (thick (ideal R) n) (readRow T n s)) (r j) = 0) :
    ∃ f : J → I → Division.Fun R U, (∀ j, linMap s (f j) = 0) ∧
      pullCols (thick (ideal R) n) f = r := by
  choose f b t using fun j => a.lift_relation u e g (r j) (p j)
  exact ⟨f,b,funext fun j => funext (t j)⟩

end QuotientSystem

end FormalModules

end ANNS.ChapterIV.SteinLimit
