module

public import ANNSUedaBridge.JetCohomologyStein

/-! # ANNS IV.2.28. A compatible lift of residue sections on the entire open -/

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
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}


open FormalModules.Vanishing FormalModules.Sequence
variable {h : IsComplexSpace R} {T : StageSystem R} {U : Opens R.space}

/-- Correct each lift on the same open, so the sequence of lifts is
compatible. Taking representatives separately would not suffice. -/
theorem compatible_lifts (a : LocalConditions h T) (u : good h U) :
    Surjective ((releaseLim T).val.app (op U)) := by
  intro z
  let P (n : ℕ) (s : Coherence.Sec (term (clouds T) n) U) :=
    (residue (term T n)).val.app (op U) s = Sequence.read (residual T) n z
  have start : ∃ s, P 0 s :=
    lift_residue (of_open (a.vanish u 0)) (Sequence.read (residual T) 0 z)
  have step (n : ℕ) (s) (b : P n s) :
      ∃ t, P (n+1) t ∧ (down (clouds T) (Nat.le_succ n)).val.app (op U) t = s :=
    correct_lift (down T (Nat.le_succ n)) (of_open (a.vanish u (n+1))) (a.onto u n)
      (Sequence.read (residual T) (n+1) z)
      s ((read_down (residual T) (Nat.le_succ n) z).trans b.symm)
  obtain ⟨s,p,b⟩ := ClosedFormal.choose_sections (term (clouds T)) U P
    (down (clouds T)) (same (clouds T)) (chain (clouds T)) start step
  obtain ⟨t,g,_⟩ := limit_sections (clouds T) U s b
  refine ⟨t,read_ext (residual T) ?_⟩
  intro n
  rw [read_release,g]
  exact p n

theorem exact_limit (a : LocalConditions h T) : (limitRow T).ShortExact := by
  apply ShortComplex.ShortExact.mk' (limitRow_exact T) (enterLim_mono T)
  apply Oka.Transfer.epi_of_lifts
  intro B z y b
  obtain ⟨A,i,v,u⟩ := basis h b
  obtain ⟨s,e⟩ := compatible_lifts a u (Coherence.cut _ i z)
  exact ⟨A,i,v,s,e⟩

end JetCohomology
end ANNS.ChapterIV.SteinLimit
