module

public import ANNSUedaBridge.CechFinal
public import Mathlib.Algebra.Colimit.Module

/-! # ANNS IV.1.27–28. Locally convex topology on a sequential direct limit. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

/-- A countable system of locally convex spaces over ℂ. We do not
require the transition maps to be embeddings, or the stages to be separated. -/
structure Sequence where
  E : ℕ → Type
  [group : ∀ n,AddCommGroup (E n)]
  [module' : ∀ n,Module ℂ (E n)]
  [top : ∀ n,TopologicalSpace (E n)]
  [additive' : ∀ n,IsTopologicalAddGroup (E n)]
  [poly : ∀ n,PolynormableSpace ℂ (E n)]
  move : ∀ n m,n ≤ m → E n →L[ℂ] E m
  same : ∀ n x,move n n le_rfl x = x
  chain : ∀ i j k (h : i ≤ j) (l : j ≤ k) x,move j k l (move i j h x) = move i k (h.trans l) x

namespace Sequence
attribute [instance] group module' top additive' poly

variable (A : Sequence)

def maps (i j : ℕ) (h : i ≤ j) := (A.move i j h).toLinearMap

def Limit := Module.DirectLimit A.E A.maps

instance : AddCommGroup A.Limit :=
  inferInstanceAs (AddCommGroup (Module.DirectLimit A.E A.maps))

instance : Module ℂ A.Limit :=
  inferInstanceAs (Module ℂ (Module.DirectLimit A.E A.maps))

def leg (n : ℕ) : A.E n →ₗ[ℂ] A.Limit := Module.DirectLimit.of ℂ ℕ A.E A.maps n

theorem leg_move {n m : ℕ} (l : n ≤ m) (x : A.E n) :
    A.leg m (A.move n m l x) = A.leg n x :=
  Module.DirectLimit.of_f (f:=A.maps) (hij:=l) (x:=x)

theorem represents (z : A.Limit) : ∃ n x,A.leg n x = z :=
  Module.DirectLimit.exists_of (G:=A.E) (f:=A.maps) z

instance : TopologicalSpace A.Limit := finalTopology A.leg

instance : IsTopologicalAddGroup A.Limit := additive A.leg
instance : PolynormableSpace ℂ A.Limit := polynormable A.leg

theorem continuous (n : ℕ) : Continuous (A.leg n) := continuous_leg A.leg n

end Sequence

end
end ANNS.ChapterIV.JetTopology
