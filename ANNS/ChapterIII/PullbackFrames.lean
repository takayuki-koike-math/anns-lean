module

public import ANNS.ChapterIII.BundleBaseChange

/-! # ANNS III.2.22. The pulled-back coordinate frames and their matrix entries -/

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

variable {B : Atlas Y} {F : Y → X} (hF : B.Regular A F)

def pullDisplay (a : P.Display) (y : Y) : (P.pullObject hF).data.Display :=
  (P.pullObject hF).data.display (B.chart y) (B.admits_chart y)
    ((P.pullObject hF).data.localFrame a)

theorem pullDisplay_base (a : P.Display) (y z : Y) :
    z ∈ (P.pullDisplay hF a y).base ↔ z ∈ (B.chart y).e.source ∧ F z ∈ a.base := Iff.rfl

theorem pullDisplay_read (a : P.Display) (y z : Y) (hz : F z ∈ a.base) (v : V (F z)) :
    (P.pullDisplay hF a y).frame.read z v = a.frame.read (F z) v :=
  ((P.pullObject hF).data.read_localFrame (i := a) hz v).trans
    ((P.baseCoordinates hF).read_eq (i := a) hz v)

theorem pullDisplay_write (a : P.Display) (y z : Y) (hz : F z ∈ a.base) (v : H r) :
    (P.pullDisplay hF a y).frame.write z v = a.frame.write (F z) v :=
  ((P.pullObject hF).data.write_localFrame (i := a) hz v).trans
    ((P.baseCoordinates hF).write_eq (i := a) hz v)

theorem pullDisplay_entry (a b : P.Display) (u v z : Y) (ha : F z ∈ a.base)
    (hb : F z ∈ b.base) (i j : Fin r) :
    (P.pullDisplay hF a u).coefficient (P.pullDisplay hF b v) i j z =
      a.coefficient b i j (F z) := by
  rw [Display.coefficient,P.pullDisplay_write hF b v z hb,P.pullDisplay_read hF a u z ha]
  rfl

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
