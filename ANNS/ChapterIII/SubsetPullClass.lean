module

public import ANNS.ChapterIII.SubsetPullProduct

/-! # ANNS III.2, after (204). Dependence on Chern classes and additivity on a model -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveMass

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X : TopCat.{0}} {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

open AnalyticGeometry Integration.Source Integration.Restriction Atlas.Paired
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] OrderedCech.has_ext

namespace OnSubset
variable {Y : TopCat.{0}} {B : Atlas Y} {φ : Y ⟶ X} (h : B.Regular A φ)

variable (t : ChernProduct.Trace B) (l r : List (Factor A))

def value (l : List (Factor A)) : ℂ := t.eval (forms h l)

theorem move (u : Factor A) :
    value h t (l ++ u :: r) = t.evalTwo (forms h (l ++ r)) (pullTwo h u) :=
  congrArg t.eval ((perm h List.perm_middle).trans (cons h u (l ++ r)))

theorem replace {u v : Factor A} (e : cl u = cl v) :
    value h t (l ++ u :: r) = value h t (l ++ v :: r) := by
  rw [move,move h t l r v]
  exact t.evalTwo_congr _ (forms_closed h _) _ _
    (congrArg ((line A).pullDR (F:=φ) (line B) h ⊤ 2) e)

theorem add {u v w : Factor A} (e : cl w = cl u + cl v) :
    value h t (l ++ w :: r) = value h t (l ++ u :: r) + value h t (l ++ v :: r) := by
  rw [move,move h t l r u,move h t l r v]
  refine (t.evalTwo_congr _ (forms_closed h _) (pullTwo h w)
    (pullTwo h u + pullTwo h v) ?_).trans (t.evalTwo_add _ _ _)
  rw [map_add]
  exact (congrArg ((line A).pullDR (F:=φ) (line B) h ⊤ 2) e).trans (map_add _ _ _)

theorem compare {u v : List (Factor A)} (e : u.map cl = v.map cl) :
    value h t (l ++ u) = value h t (l ++ v) := by
  induction u generalizing v l with
  | nil =>
    simp only [List.map_nil,eq_comm,List.map_eq_nil_iff] at e
    rw [e]
  | cons a u ih =>
    cases v with
    | nil => simp at e
    | cons b v =>
      obtain ⟨he,he'⟩ := List.cons.inj e
      rw [replace h t l u he]
      exact (show value h t (l ++ b :: u) = value h t (l ++ b :: v) by
        simpa only [List.append_assoc,List.singleton_append] using ih (l++[b]) he')

end OnSubset


end ANNS.ChapterIII.ComplexGeometry.CurveMass