module

public import ANNS.ChapterIII.ChernProductDescent

/-! # ANNS III.2.146, (202)–(204). Metric independence and the tensor law in every slot -/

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

namespace Trace
variable (t : Trace A) (l r : List (Factor A))

theorem move (u : Factor A) :
    t.number (l ++ u :: r) = t.number (u :: (l ++ r)) :=
  t.perm List.perm_middle

theorem replace {u v : Factor A} (e : cl u = cl v) :
    t.number (l ++ u :: r) = t.number (l ++ v :: r) := by
  rw [t.move,t.move l r v,t.head_congr _ e]

theorem slot_add {u v w : Factor A} (e : cl w = cl u + cl v) :
    t.number (l ++ w :: r) = t.number (l ++ u :: r) + t.number (l ++ v :: r) := by
  rw [t.move,t.move l r u,t.move l r v,t.head_add _ e]

theorem same_classes {u v : List (Factor A)} (e : u.map cl = v.map cl) :
    t.number (l ++ u) = t.number (l ++ v) := by
  induction u generalizing v l with
  | nil =>
    simp only [List.map_nil,eq_comm,List.map_eq_nil_iff] at e
    rw [e]
  | cons a u ih =>
    cases v with
    | nil => simp at e
    | cons b v =>
      obtain ⟨h,h'⟩ := List.cons.inj e
      rw [t.replace l u h]
      exact (show t.number (l ++ b :: u) = t.number (l ++ b :: v) by
        simpa only [List.append_assoc,List.singleton_append] using ih (l++[b]) h')

theorem metric_slot (L : HolBundle.Object A 1) (h h' : L.data.Metric) :
    t.number (l ++ ⟨L,h⟩ :: r) = t.number (l ++ ⟨L,h'⟩ :: r) :=
  t.replace l r (congrArg (pullDR (F := 𝟙 (TopCat.of X)) L.data (line A) (Atlas.identity A)
    ⊤ 2) (h'.mini_2_21 h ⊤))

variable [T2Space X] [ParacompactSpace X]

theorem tensor_slot (h : IsComplexSpace A.object) (u v : Factor A)
    (m : (Line.tensor u.obj v.obj).data.Metric) :
    t.number (l ++ ⟨Line.tensor u.obj v.obj,m⟩ :: r) =
      t.number (l ++ u :: r) + t.number (l ++ v :: r) :=
  t.slot_add l r (cl_tensor h u v m)

end Trace

end ANNS.ChapterIII.ComplexGeometry.ChernProduct