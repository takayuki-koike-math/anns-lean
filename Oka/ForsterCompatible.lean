module

public import Oka.ForsterFrameLimit

/-! The closed complex vector space of compatible bounded local lifts on a countable cover. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

def Frame.Lifts (F : Frame M n) : Prop :=
  ∀ s : Sec M ⊤, ∃ a : F.Row, ∀ ⦃x : X⦄ (h : x ∈ F.U),
    F.value h a = atGerm s x

structure FrameCover (M : SheafOfModules.{0} X.R) (n d : ℕ) where
  T : Type
  countable : Countable T
  F : T → Frame M n
  bound : ∀ i, Fintype.card (F i).I ≤ d
  lifts : ∀ i, (F i).Lifts
  cover : ∀ x : X, ∃ i, x ∈ (F i).U

attribute [instance] FrameCover.countable

namespace FrameCover
variable (C : FrameCover M n d)

abbrev Family := ∀ i, (C.F i).Row

def compatible : Submodule ℂ C.Family where
  carrier := {a | ∀ (x : X) (i j : C.T) (hi : x ∈ (C.F i).U) (hj : x ∈ (C.F j).U),
    (C.F i).value hi (a i) = (C.F j).value hj (a j)}
  zero_mem' _ i j hi hj := ((C.F i).zero hi).trans ((C.F j).zero hj).symm
  add_mem' := by
    intro a b ha hb x i j hi hj
    simp only [Pi.add_apply,Frame.add,ha x i j hi hj,hb x i j hi hj]
  smul_mem' := by
    intro z a ha x i j hi hj
    simp only [Pi.smul_apply,Frame.scaled,ha x i j hi hj]

abbrev Parameters := ↥C.compatible

theorem closed : IsClosed (C.compatible : Set C.Family) := by
  apply IsSeqClosed.isClosed
  intro a b h t x i j hi hj
  exact (C.F i).limit (C.F j) hi hj (tendsto_pi_nhds.mp t i)
    (tendsto_pi_nhds.mp t j) (fun r => h r x i j hi hj)

instance metrizable : IsCompletelyMetrizableSpace C.Parameters :=
  C.closed.isCompletelyMetrizableSpace

theorem entry (i : C.T) (j : Fin n) : Continuous (fun a : C.Parameters => a.val i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)

end FrameCover
end Oka.Grauert.Forster
