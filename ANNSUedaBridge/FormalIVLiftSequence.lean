module

public import ANNSUedaBridge.FormalIVLiftKilled

/-! # ANNS IV.2.16. Prescribing the projection to any given level on simultaneous Stein opens -/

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

open Sequence

theorem Sequence.same (T : StageSystem R) (n : ℕ) :
    down T (le_refl n) = 𝟙 _ := T.map_id (op n)

theorem Sequence.chain (T : StageSystem R) {l : ℕ} (d : l ≤ n) (e : n ≤ m) :
    down T e ≫ down T d = down T (d.trans e) :=
  (T.map_comp (homOfLE e).op (homOfLE d).op).symm

theorem Sequence.lift (T : StageSystem R)
    (a : ∀ i, Surjective ((down T (Nat.le_succ i)).val.app (op U))) (n : ℕ) :
    Surjective ((leg T n).val.app (op U)) := by
  intro z
  obtain ⟨t,b,e⟩ := prescribe (term T) U (down T) (same T) (chain T) a n z
  obtain ⟨s,g,_⟩ := limit_sections T U t e
  exact ⟨s,(g n).trans b⟩

theorem lift_level {h : IsFormal R} (u : Compact.Simultaneous h U)
    (k : Coherent M) (n : ℕ) :
    Surjective ((projection M n).val.app (op U)) := by
  intro t
  obtain ⟨s,e⟩ := Sequence.lift (U := U) (reductions M)
    (fun i => lift_transition u k (Nat.le_succ i)) n t
  obtain ⟨w,b,_⟩ := sections_unique h k (U := U) (z := fun j => read (reductions M) j s)
    (fun d => read_down (reductions M) d s)
  exact ⟨w,(b n).trans e⟩

theorem lift_stage {h : IsFormal R} (u : Compact.Simultaneous h U)
    (k : Coherent M) (n : ℕ) :
    Surjective ((toStage M n).val.app (op U)) := by
  intro t
  obtain ⟨s,e⟩ := lift_level u k n ((stageIso M n).inv.val.app (op U) t)
  refine ⟨s,?_⟩
  rw [← stageIso_hom]
  change (stageIso M n).hom.val.app (op U) ((projection M n).val.app (op U) s) = t
  rw [e]
  exact congrArg (fun f : imageStage M n ⟶ imageStage M n => f.val.app (op U) t)
    (stageIso M n).inv_hom_id

end FormalModules

end ANNS.ChapterIV.SteinLimit
