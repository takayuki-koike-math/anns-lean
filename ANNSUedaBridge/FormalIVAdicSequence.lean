module

public import ANNSUedaBridge.FormalIVLiftSequence

/-! # ANNS IV.2.16. Adic transition maps on the common ringed space -/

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

/-- Direct images, with the transition morphisms realizing the quotients.
The annihilation condition at order m follows by taking n = m. -/
structure QuotientSystem (T : StageSystem R) : Prop where
  coherent : ∀ m, Coherent (term T m)
  epi : ∀ {n m} (d : n ≤ m), Epi (down T d)
  zero : ∀ {n m} (d : n ≤ m) (y : R.space) (z : At (term T m) y),
    atMap (down T d) y z = 0 ↔ z ∈ part ((ideal R).atPoint y) (At (term T m) y) n

theorem reductions_quotient (h : IsFormal R) (k : Coherent M) :
    QuotientSystem (reductions M) where
  coherent := level_coherent h k
  epi d := transition_epi M d
  zero d _ z := transition_zero h k.1 d z

namespace QuotientSystem
variable (a : QuotientSystem T)
include a

theorem killed (m : ℕ) : Killed (term T m) m := by
  intro y
  have := a.epi (le_refl m)
  exact part_eq_bot _ (at_surjective (down T (le_refl m)) y)
    (fun z => (a.zero _ _ z).mpr)

theorem lift_down {h : IsFormal R} (u : Compact.Simultaneous h U) (d : n ≤ m) :
    Surjective ((down T d).val.app (op U)) := by
  have := a.epi d
  exact lift_killed u (a.coherent m) (a.coherent n) (a.killed m) (down T d)

theorem lift_leg {h : IsFormal R} (u : Compact.Simultaneous h U) (n : ℕ) :
    Surjective ((leg T n).val.app (op U)) :=
  Sequence.lift T (fun i => a.lift_down u (Nat.le_succ i)) n

theorem leg_epi (h : IsFormal R) (n : ℕ) : Epi (leg T n) := by
  apply Oka.Transfer.epi_of_lifts
  intro B t y b
  obtain ⟨A,i,v,q⟩ := Compact.simultaneous_basis h b
  obtain ⟨s,e⟩ := a.lift_leg q n (Coherence.cut _ i t)
  exact ⟨A,i,v,s,e⟩

end QuotientSystem

end FormalModules

end ANNS.ChapterIV.SteinLimit
