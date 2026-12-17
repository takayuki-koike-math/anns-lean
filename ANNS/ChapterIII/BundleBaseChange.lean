module

public import ANNS.ChapterIII.RealDisplay
public import ANNS.ChapterIII.CoordinateBundle
public import ANNS.ChapterIII.DualLocalFrame

/-! # ANNS III.2.22. Holomorphic pullback on the actual family of fibers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

variable {B : Atlas Y} {F : Y → X}

theorem read_localFrame {i : P.I} (hi : x ∈ P.U i) (v : V x) :
    (P.localFrame i).read x v = P.read i x v := by
  let y : P.U i := ⟨x,hi⟩
  have h : (P.localFrame i).read x = P.read i x := by
    apply ((P.localFrame i).basis y).ext
    intro j
    rw [Dual.read_basis P y j,← (P.localFrame i).column hi j,(P.localFrame i).read_write hi]
  rw [h]

theorem write_localFrame {i : P.I} (hi : x ∈ P.U i) (v : H r) :
    (P.localFrame i).write x v = P.write i x v := by
  apply (P.frameEquiv i x hi).injective
  change P.read i x _ = P.read i x _
  rw [P.read_write hi,← P.read_localFrame hi,(P.localFrame i).read_write hi]

theorem Display.good_change {P : Presentation A V r} (a b : P.Display)
    (ha : x ∈ a.base) (hb : x ∈ b.base) (v : H r) :
    A.Good (fun z ↦ b.frame.read z (a.frame.write z v)) x := by
  let T (z : X) := ((b.frame.read z).comp (a.frame.write z)).toContinuousLinearMap
  have ht : A.Good T x := good_columns.mpr fun j ↦
    (b.frame.good_iff (b.valid hb)).mp (a.frame.column_good (a.valid ha) j)
  exact ht.clm_apply (good_const v)

def baseCoordinates (hF : B.Regular A F) :
    Coordinates B (fun y ↦ V (F y)) r where
  I := P.Display
  U a := ⟨F ⁻¹' (a.base : Set X),a.base.isOpen.preimage hF.continuous⟩
  cover y := P.displays_cover (F y)
  read a y := a.frame.read (F y)
  write a y := a.frame.write (F y)
  left a _ ha := a.frame.write_read (a.valid ha)
  right a _ ha := a.frame.read_write (a.valid ha)
  good a b y ha hb v := (a.good_change b ha hb v).comp (hF y)

def pullObject (hF : B.Regular A F) : Object B r :=
  (P.baseCoordinates hF).object

theorem pull_fiber (hF : B.Regular A F) (y : Y) :
    (P.pullObject hF).V y = V (F y) := rfl

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
