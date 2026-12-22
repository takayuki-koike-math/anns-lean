module

public import ANNSUedaBridge.FormalIVSequenceFrame

/-! # ANNS IV.2.16. Solving a linear equation without changing prescribed finite coefficients -/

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

theorem adjust (u : Compact.Simultaneous h U) (e : Framed (ideal R) U)
    (g : Spans (term T 0) (readRow T 0 s)) (d : n ≤ m)
    (t : Coherence.Sec (limit T) U) (c : I → Division.Fun R U)
    (p : linMap (readRow T n s) c = read T n t) :
    ∃ v : I → Division.Fun R U, linMap (readRow T m s) v = read T m t ∧
      ∀ i, v i - c i ∈ (ideal R).onOpen U ^ (n+1) := by
  let z := read T m t - linMap (readRow T m s) c
  have vz (y : R.space) (l : y ∈ U) :
      atGerm (term T m) l z ∈ part ((ideal R).atPoint y) (At (term T m) y) n := by
    rw [← a.zero d,atGerm_map]
    dsimp only [z]
    rw [map_sub,read_down,down_linear,p,sub_self,map_zero]
  obtain ⟨v,w,q⟩ := solve_power u (a.coherent m) (a.killed m)
    e (a.frame g m) z vz
  refine ⟨v+c,?_,?_⟩
  · rw [map_add,q]
    exact sub_add_cancel _ _
  intro i
  rw [Pi.add_apply,add_sub_cancel_right]
  exact w i

theorem coefficients_at (u : Compact.Simultaneous h U) (e : Framed (ideal R) U)
    (g : Spans (term T 0) (readRow T 0 s))
    (t : Coherence.Sec (limit T) U) (c : I → Division.Fun R U)
    (p : linMap (readRow T n s) c = read T n t) :
    ∃ v : ℕ → I → Division.Fun R U, v n = c ∧
      (∀ m, linMap (readRow T m s) (v m) = read T m t) ∧
      ∀ m i, v (m+1) i - v m i ∈ (ideal R).onOpen U ^ (m+1) := by
  let F (m : ℕ) := {w : I → Division.Fun R U //
    linMap (readRow T m s) w = read T m t ∧ (m ≤ n → w = c)}
  have small (i : ℕ) (d : i ≤ n) : linMap (readRow T i s) c = read T i t := by
    rw [← down_linear T d,p,read_down]
  have step (i : ℕ) (w : F i) :
      ∃ v : F (i+1), ∀ j, v.val j - w.val j ∈ (ideal R).onOpen U ^ (i+1) := by
    by_cases d : i+1 ≤ n
    · refine ⟨⟨c,small _ d,fun _ => rfl⟩,fun j => ?_⟩
      rw [w.property.2 ((Nat.le_succ i).trans d)]
      change c j - c j ∈ _
      rw [sub_self]
      exact Ideal.zero_mem _
    obtain ⟨v,r,k⟩ := a.adjust u e g (Nat.le_succ i) t w.val w.property.1
    exact ⟨⟨v,r,fun q => (d q).elim⟩,k⟩
  let v : ∀ i, F i := Nat.rec (motive := F) ⟨c,small _ (Nat.zero_le _),fun _ => rfl⟩
    (fun i w => (step i w).choose)
  exact ⟨fun i => (v i).val,(v n).property.2 le_rfl,fun i => (v i).property.1,
    fun i => (step i (v i)).choose_spec⟩

end QuotientSystem

end FormalModules

end ANNS.ChapterIV.SteinLimit
