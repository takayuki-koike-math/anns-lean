module

public import ANNSUedaBridge.FormalIVTowerConditions
public import ANNSUedaBridge.FormalIVCorrectLift
public import ANNSUedaBridge.FormalIVLimitKernel
public import ANNSUedaBridge.FormalIVLiftSequence

/-! # ANNS IV.2.16. Lifting a compatible family of local residue classes -/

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

namespace Vanishing

open Sequence

namespace OnStein
variable {h : IsFormal R} {T : StageSystem R} (a : OnStein h T)
include a

theorem lift_release (u : Compact.Simultaneous h U) :
    Surjective ((releaseLim T).val.app (op U)) := by
  intro z
  let P (n : ℕ) (s : Coherence.Sec (term (clouds T) n) U) :=
    (residue (term T n)).val.app (op U) s = read (residual T) n z
  have start : ∃ s, P 0 s := lift_residue (a.vanish u 0) (read (residual T) 0 z)
  have step (n : ℕ) (s) (b : P n s) :
      ∃ t, P (n+1) t ∧ (down (clouds T) (Nat.le_succ n)).val.app (op U) t = s := by
    exact correct_lift (down T (Nat.le_succ n)) (a.vanish u (n+1)) (a.onto u n)
      (read (residual T) (n+1) z) s ((read_down (residual T) (Nat.le_succ n) z).trans b.symm)
  obtain ⟨s,p,b⟩ := ClosedFormal.choose_sections (term (clouds T)) U P
    (down (clouds T)) (same (clouds T)) (chain (clouds T)) start step
  obtain ⟨t,g,_⟩ := limit_sections (clouds T) U s b
  refine ⟨t,read_ext (residual T) ?_⟩
  intro n
  rw [read_release,g]
  exact p n

theorem release_epi : Epi (releaseLim T) := by
  apply Oka.Transfer.epi_of_lifts
  intro B z y b
  obtain ⟨A,i,v,u⟩ := Compact.simultaneous_basis h b
  obtain ⟨s,e⟩ := a.lift_release u (Coherence.cut _ i z)
  exact ⟨A,i,v,s,e⟩

theorem exact : (limitRow T).ShortExact :=
  ShortComplex.ShortExact.mk' (limitRow_exact T) (enterLim_mono T) a.release_epi

end OnStein

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit
