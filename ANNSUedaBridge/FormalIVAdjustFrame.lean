module

public import ANNSUedaBridge.FormalIVSolvePower

/-! # ANNS IV.2.16. Lifting coefficients through a transition, with their prescribed lower values -/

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

abbrev projectRow (n : ℕ) (s : I → Coherence.Sec M U) (i : I) : Coherence.Sec (level M n) U :=
  (projection M n).val.app (op U) (s i)

theorem lin_project (n : ℕ) (s : I → Coherence.Sec M U) (a : I → Division.Fun R U) :
    (projection M n).val.app (op U) (linMap s a) = linMap (projectRow n s) a := by
  rw [linear_apply,linear_apply]
  simp only [map_sum,map_smul,projectRow]

theorem down_project (d : n ≤ m) (s : Coherence.Sec M U) :
    (transition M d).val.app (op U) ((projection M m).val.app (op U) s) =
      (projection M n).val.app (op U) s :=
  congrArg (fun f : M ⟶ level M n => f.val.app (op U) s) (Powers.proj_down (ideal R) M d)

theorem down_lin (d : n ≤ m) (s : I → Coherence.Sec M U) (a : I → Division.Fun R U) :
    (transition M d).val.app (op U) (linMap (projectRow m s) a) =
      linMap (projectRow n s) a := by
  rw [← lin_project,down_project,lin_project]

theorem adjust {h : IsFormal R} (u : Compact.Simultaneous h U)
    (k : Coherent M) (e : Framed (ideal R) U)
    {s : I → Coherence.Sec M U} (g : Spans M s)
    (d : n ≤ m) (t : Coherence.Sec (level M m) U)
    (a : I → Division.Fun R U)
    (b : (transition M d).val.app (op U) t = linMap (projectRow n s) a) :
    ∃ c : I → Division.Fun R U, linMap (projectRow m s) c = t ∧
      ∀ i, c i - a i ∈ (ideal R).onOpen U ^ (n+1) := by
  let z := t - linMap (projectRow m s) a
  have vz (y : R.space) (l : y ∈ U) :
      atGerm (level M m) l z ∈ part ((ideal R).atPoint y) (At (level M m) y) n := by
    rw [← transition_zero h k.1 d,atGerm_map]
    dsimp only [z]
    rw [map_sub,b,down_lin,sub_self,map_zero]
  obtain ⟨v,w,q⟩ := solve_power u (level_coherent h k m) (level_killed h k.1 m)
    e (map_spans (projection M m) g) z vz
  refine ⟨v+a,?_,?_⟩
  · rw [map_add]
    change linMap (projectRow m s) v = z at q
    rw [q]
    exact sub_add_cancel _ _
  intro i
  rw [Pi.add_apply,add_sub_cancel_right]
  exact w i

end FormalModules

end ANNS.ChapterIV.SteinLimit
