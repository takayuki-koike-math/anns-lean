module

public import ANNS.ChapterI.CircleWinding
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # ANNS I.7.1(iv) — one-point union of two actual unit circles
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace

namespace ANNS.AlgebraicTopology.TwoCircles

/-- Identify the two distinguished points in the disjoint union. -/
def rel (x y : Circle ⊕ Circle) : Prop := x = .inl 1 ∧ y = .inr 1

abbrev Wedge := Quot rel

def left : C(Circle, Wedge) :=
  ⟨Quot.mk rel ∘ Sum.inl,continuous_quot_mk.comp continuous_inl⟩

def right : C(Circle, Wedge) :=
  ⟨Quot.mk rel ∘ Sum.inr,continuous_quot_mk.comp continuous_inr⟩

def origin : Wedge := left 1

theorem right_one : right 1 = origin := (Quot.sound (r := rel) ⟨rfl,rfl⟩).symm

theorem wedge_local : LocallyPathConnectedSpace Wedge :=
  let : LocallyPathConnectedSpace Circle := circleCover_quotient.toIsQuotientMap.locallyPathConnectedSpace
  (isQuotientMap_quot_mk (r := rel)).locallyPathConnectedSpace

theorem join_origin (x : Wedge) : Joined origin x := by
  induction x using Quot.inductionOn with
  | _ p =>
    cases p with
    | inl z => exact (PathConnectedSpace.joined 1 z).map left.continuous
    | inr z =>
      rw [← right_one]
      exact (PathConnectedSpace.joined 1 z).map right.continuous

theorem wedge_path : PathConnectedSpace Wedge :=
  ⟨⟨origin⟩,fun x y ↦ (join_origin x).symm.trans (join_origin y)⟩

variable {Y : Type*} [TopologicalSpace Y]

def glue (f g : C(Circle,Y)) (h : f 1 = g 1) : C(Wedge,Y) :=
  have he : ∀ p q, rel p q → Sum.elim f g p = Sum.elim f g q := by
    rintro _ _ ⟨rfl,rfl⟩
    exact h
  ⟨Quot.lift _ he,continuous_quot_lift he (f.continuous.sumElim g.continuous)⟩

open unitInterval
theorem circleCover_one : circleCover 1 = 1 := by
  simp [circleCover, Circle.exp_two_pi]

def loop (f : C(Circle,Wedge)) (hf : f 1 = origin) : Path origin origin where
  toFun t := f (circleCover t)
  continuous_toFun := f.continuous.comp (circleCover_covering.continuous.comp continuous_subtypeVal)
  source' := by simp [circleCover_zero,hf]
  target' := by simp [circleCover_one,hf]

def first : Path origin origin := loop left rfl
def second : Path origin origin := loop right right_one

end ANNS.AlgebraicTopology.TwoCircles
