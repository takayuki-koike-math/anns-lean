module

public import ANNSUedaBridge.FormalIVAdjustFrame

/-! # ANNS IV.2.16. A compatible sequence of representatives over one Stein open set -/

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

def Compatible (M : Sh R) (U : Opens R.space) (z : ∀ n, Coherence.Sec (level M n) U) : Prop :=
  ∀ {n m} (d : n ≤ m), (transition M d).val.app (op U) (z m) = z n

theorem represent {h : IsFormal R} (u : Compact.Simultaneous h U)
    (k : Coherent M) (e : Framed (ideal R) U)
    {s : I → Coherence.Sec M U} (g : Spans M s)
    {z : ∀ n, Coherence.Sec (level M n) U} (w : Compatible M U z) :
    ∃ a : ℕ → I → Division.Fun R U,
      (∀ n, linMap (projectRow n s) (a n) = z n) ∧
        ∀ n i, a (n+1) i - a n i ∈ (ideal R).onOpen U ^ (n+1) := by
  let F (n : ℕ) := {a : I → Division.Fun R U // linMap (projectRow n s) a = z n}
  obtain ⟨a0,b⟩ := solve_killed u (level_coherent h k 0) (n := 0)
    (level_killed h k.1 0) (map_spans (projection M 0) g) (z 0)
  have step (n : ℕ) (a : F n) : ∃ c : F (n+1), ∀ i, c.val i - a.val i ∈
      (ideal R).onOpen U ^ (n+1) := by
    obtain ⟨v,l,t⟩ := adjust u k e g (Nat.le_succ n) (z (n+1)) a.val
      ((w (Nat.le_succ n)).trans a.property.symm)
    exact ⟨⟨v,l⟩,t⟩
  let t : ∀ n, F n := Nat.rec (motive := F) ⟨a0,b⟩ (fun n c => (step n c).choose)
  exact ⟨fun n => (t n).val,fun n => (t n).property,fun n => (step n (t n)).choose_spec⟩

theorem realize_coefficients (h : IsFormal R) (a : ℕ → Ringed.Sections R.space U)
    (e : ∀ n, a (n+1) - a n ∈ (ideal R).onOpen U ^ (n+1)) :
    ∃ t : Ringed.Sections R.space U, ∀ n,
      (thick (ideal R) n).restriction U t = (thick (ideal R) n).restriction U (a n) := by
  obtain ⟨v,b⟩ := coefficients ((ideal R).onOpen U) a e
  obtain ⟨t,w⟩ := (Compact.open_bijective h U).2
    (FormalSpace.OpenTower.realize (ideal R) U v)
  refine ⟨t,fun n => ?_⟩
  rw [← FormalSpace.project_analytic,w]
  exact FormalSpace.OpenTower.realize_project (ideal R) U v (b n).symm

end FormalModules

end ANNS.ChapterIV.SteinLimit
