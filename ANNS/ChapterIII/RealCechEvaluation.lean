module

public import ANNS.ChapterIII.RealFormSheaf
public import ANNS.ChapterII.ContinuousCechPrimitive

/-! # ANNS III.2.22. Ordered Čech differential evaluated in a chart -/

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

variable {X Y : TopCat.{0}}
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

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

namespace RealCech

variable {P} {ι : Type} {Q : ι → Opens X}
open ExponentialSequence

def point (a : P.Display) (x : X) :
    S (P.realSheaf k).obj U →+ Bidegree.Alg a.dim where
  toFun v := realAt (P := P) (k := k) (U := U) v a x
  map_zero' := map_zero (evaluate (a.cut U).domain (a.e x))
  map_add' _ _ := map_add (evaluate (a.cut U).domain (a.e x)) _ _

def ev (c : Comparison.A (P.realSheaf k) Q n) (t : Fin (n+1) → ι)
    (a : P.Display) (x : X) := point a x (c t)

theorem ev_diff (c : Comparison.A (P.realSheaf k) Q n) (t : Fin (n+2) → ι)
    (a : P.Display) (x : X) (ha : x ∈ a.base) (hx : x ∈ meet Q t) :
    ev (Comparison.d (P.realSheaf k) Q n c) t a x =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • ev c (t ∘ i.succAbove) a x := by
  rw [ev,coboundary_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul]
  exact congrArg (((-1 : ℤ)^i.val) • ·)
    (realAt_smaller (P := P) (k := k) (c (t ∘ i.succAbove)) a (meet_le Q i.succAbove t) ha hx)

theorem inserted (c : Comparison.A (P.realSheaf k) Q (n+1))
    (hc : Comparison.d (P.realSheaf k) Q (n+1) c = 0)
    (t : Fin (n+2) → ι) (a : P.Display) (x : X) (ha : x ∈ a.base)
    (hx : x ∈ meet Q t) (j : ι) (hj : x ∈ Q j) :
    (∑ i : Fin (n+2), (-1 : ℤ)^i.val • ev c (Fin.cons j (t ∘ i.succAbove)) a x) =
      ev c t a x := by
  have e := ev_diff c _ a x ha (cons_mem t hx hj)
  rw [hc,ev,Pi.zero_apply,map_zero,Fin.sum_univ_succ] at e
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,
    Finset.sum_neg_distrib,drop_insert,drop_insert_succ] at e
  rw [← sub_eq_add_neg] at e
  exact (sub_eq_zero.mp e.symm).symm

end RealCech


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
