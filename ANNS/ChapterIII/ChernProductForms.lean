module

public import ANNS.ChapterIII.ChernDivisorSymmetry
public import ANNS.ChapterIII.GradedLeibniz

/-! # ANNS III.2.146, (202)–(204). Products of closed normalized curvatures and arbitrary permutations -/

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

structure Factor (A : Atlas X) where
  obj : HolBundle.Object A 1
  metric : obj.data.Metric

def unitForm (A : Atlas X) : ScalarForm A where
  val _ := 1
  change _ _ _ _ _ := (map_one _).symm

theorem unit_closed : ClosedTest (unitForm A) := by
  intro a
  have hm : (1 : Local a.domain) ∈ degree a.domain 0 0 := by
    simpa only [map_one] using scalar_degree (1 : Scalar a.domain)
  have h := exterior_wedge hm 1
  simp only [mul_one,one_mul,Nat.add_zero,pow_zero,one_smul] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

def product : List (Factor A) → ScalarForm A
  | [] => unitForm A
  | v :: l => wedge (curvature v.metric) (product l)

theorem product_closed (l : List (Factor A)) : ClosedTest (product l) := by
  induction l with
  | nil => exact unit_closed
  | cons v l ih =>
    intro a
    have h : d (direction a.domain) (read a (curvature v.metric)) = 0 :=
      curvature_closed _ a
    have j : d (direction a.domain) (read a (product l)) = 0 := ih a
    change d (direction a.domain) (read a (curvature v.metric) * read a (product l)) = 0
    rw [exterior_wedge (curvature_type _ a),h,j,mul_zero,smul_zero,zero_mul,add_zero]

theorem forms_ext {α β : ScalarForm A} (he : ∀ a : (line A).Display,read a α = read a β) :
    α = β := by
  have e : α.val = β.val := funext fun a => he a.val
  cases α
  cases β
  cases e
  rfl

theorem product_swap (v w : Factor A) (l : List (Factor A)) :
    product (v :: w :: l) = product (w :: v :: l) := by
  apply forms_ext
  intro a
  have h := congrArg (read a) (wedge_commute v.metric w.metric)
  change read a (curvature v.metric) * read a (curvature w.metric) =
    read a (curvature w.metric) * read a (curvature v.metric) at h
  change read a (curvature v.metric) * (read a (curvature w.metric) * read a (product l)) =
    read a (curvature w.metric) * (read a (curvature v.metric) * read a (product l))
  rw [← mul_assoc,h,mul_assoc]

theorem product_perm {l l' : List (Factor A)} (e : l.Perm l') :
    product l = product l' := by
  induction e with
  | nil => rfl
  | cons a _ ih => rw [product,product,ih]
  | swap => exact product_swap _ _ _
  | trans _ _ h j => exact h.trans j

theorem product_pair (u v : Factor A) :
    product [u,v] = wedge (curvature u.metric) (curvature v.metric) := by
  apply forms_ext
  intro a
  change read a (curvature u.metric) * (read a (curvature v.metric) * 1) =
    read a (curvature u.metric) * read a (curvature v.metric)
  rw [mul_one]

end ANNS.ChapterIII.ComplexGeometry.ChernProduct