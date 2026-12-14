module

public import ANNS.ChapterI.HurewiczSplit
public import Mathlib.Analysis.Convex.Contractible

/-! # A triangle relation for an arbitrary singular two-simplex
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Convexity unitInterval
open scoped Simplicial
universe u v

namespace ANNS.AlgebraicTopology.Hurewicz

variable {X : Type u} [TopologicalSpace X] {x y z : X}

open Triangle

def bottom : Path ((0,0) : I × I) (1,0) where
  toFun t := (t,0)
  source' := rfl
  target' := rfl

def east : Path ((1,0) : I × I) (1,1) where
  toFun t := (1,t)
  source' := rfl
  target' := rfl

def west : Path ((0,0) : I × I) (0,1) where
  toFun t := (0,t)
  source' := rfl
  target' := rfl

def north : Path ((0,1) : I × I) (1,1) where
  toFun t := (t,1)
  source' := rfl
  target' := rfl

theorem square_rel (F : C(I × I,X)) :
    ((bottom.map F.continuous).trans (east.map F.continuous)).Homotopic
    ((west.map F.continuous).trans (north.map F.continuous)) := by
  let : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,le_rfl,zero_le_one⟩
  have h := (SimplyConnectedSpace.paths_homotopic
      (bottom.trans east) (west.trans north)).map F
  rwa [Path.map_trans,Path.map_trans] at h

theorem top_const (s : I) : squareToTriangle (s,1) = squareToTriangle (0,1) := by
  ext i
  fin_cases i <;> simp

def squash (s : C(Simplex,X)) : C(I × I,X) := s.comp squareMap

theorem north_const (s : C(Simplex,X)) (t : I) :
    squash s (t,1) = squash s (0,1) :=
  congrArg s (top_const t)

end ANNS.AlgebraicTopology.Hurewicz
