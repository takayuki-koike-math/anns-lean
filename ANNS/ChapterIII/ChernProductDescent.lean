module

public import ANNS.ChapterIII.ChernProductClass
public import ANNS.ChapterIII.ChernIntegrationTrace

/-! # ANNS III.2.146, (202)–(204). Factoring each variable through the real first Chern class -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.ChernProduct

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}


open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory AnalyticGeometry
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

theorem wedge_closed_right {v w : Local Ω} (hv : v ∈ totalDegree Ω k)
    (hw : d (direction Ω) w = 0) :
    d (direction Ω) (v*w) = d (direction Ω) v * w := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨_,_,_,e⟩ := h
    rw [exterior_wedge e,hw,mul_zero,smul_zero,add_zero]
  | zero => rw [zero_mul,map_zero,zero_mul]
  | add _ _ _ _ h e => rw [add_mul,map_add,h,e,map_add,add_mul]
  | smul _ _ _ h => rw [smul_mul_assoc,map_smul,h,map_smul,smul_mul_assoc]

namespace Trace
variable (t : Trace A) (η : ScalarForm A)

def evalTwo (v : (line A).ClosedReal ⊤ 2) :=
  t.eval (wedge ((line A).asBase v.val) η)

theorem evalTwo_add (u v : (line A).ClosedReal ⊤ 2) :
    t.evalTwo η (u + v) = t.evalTwo η u + t.evalTwo η v := by
  unfold evalTwo
  rw [← t.add]
  exact congrArg t.eval (forms_ext fun _ => add_mul _ _ _)

theorem evalTwo_exact (he : ClosedTest η) (w : (line A).RealForms ⊤ 1) :
    t.evalTwo η ((line A).closedD ⊤ 1 w) = 0 := by
  refine (congrArg t.eval ?_).trans (t.stokes (wedge ((line A).asBase w) η))
  apply forms_ext
  intro a
  exact (wedge_closed_right (w.property.2 ⟨a,le_top⟩).1 (w := read a η) (he a)).symm

theorem evalTwo_congr (he : ClosedTest η) (u v : (line A).ClosedReal ⊤ 2)
    (eq : (line A).drClass ⊤ 2 u = (line A).drClass ⊤ 2 v) :
    t.evalTwo η u = t.evalTwo η v := by
  obtain ⟨w,hw⟩ := ((line A).dr_equal_iff (k:=1) u v).mp eq
  calc
    _ = t.evalTwo η ((line A).closedD ⊤ 1 w + v) := congrArg _ (sub_eq_iff_eq_add.mp hw.symm)
    _ = _ := by rw [t.evalTwo_add,t.evalTwo_exact η he,zero_add]

def number (l : List (Factor A)) := t.eval (product l)

theorem perm {l l' : List (Factor A)} (e : l.Perm l') : t.number l = t.number l' :=
  congrArg t.eval (product_perm e)

theorem head_congr {u v : Factor A} (l : List (Factor A)) (e : cl u = cl v) :
    t.number (u::l) = t.number (v::l) :=
  t.evalTwo_congr _ (product_closed l) (cycle u) (cycle v) e

theorem head_add {u v w : Factor A} (l : List (Factor A)) (e : cl w = cl u + cl v) :
    t.number (w::l) = t.number (u::l) + t.number (v::l) := by
  refine (t.evalTwo_congr _ (product_closed l) (cycle w) (cycle u + cycle v) ?_).trans
    (t.evalTwo_add _ _ _)
  rw [map_add]
  exact e

end Trace

end ANNS.ChapterIII.ComplexGeometry.ChernProduct