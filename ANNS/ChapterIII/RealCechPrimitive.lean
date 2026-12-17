module

public import ANNS.ChapterIII.AveragedSections
public import ANNS.ChapterIII.RealCechEvaluation

/-! # ANNS III.2.22. A smooth contracting homotopy for the augmented row -/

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

variable (w : P.Cutoffs Q)

def primitive (c : Comparison.A (P.realSheaf k) Q (n+1)) :
    Comparison.A (P.realSheaf k) Q n := fun t ↦
  w.combine (U := meet Q t) (D := fun i ↦ meet Q (Fin.cons i t)) (k := k)
    (fun i ↦ c (Fin.cons i t)) (fun _ _ h ↦ cons_mem _ h.2 h.1)

theorem ev_primitive (c : Comparison.A (P.realSheaf k) Q (n+1))
    (t : Fin (n+1) → ι) (a : P.Display) (x : X)
    (ha : x ∈ a.base) (hx : x ∈ meet Q t) :
    RealCech.ev (primitive w c) t a x =
      ∑ j ∈ w.ref.finsupport x, (w.normWeight j x : ℂ) •
        RealCech.ev c (Fin.cons j.1 t) a x :=
  w.combine_eq (D := fun i ↦ meet Q (Fin.cons i t)) (k := k) (U := meet Q t)
    (fun i ↦ c (Fin.cons i t)) (fun _ _ h ↦ cons_mem _ h.2 h.1) a ha hx

theorem d_primitive (c : Comparison.A (P.realSheaf k) Q (n+1))
    (hc : Comparison.d (P.realSheaf k) Q (n+1) c = 0) :
    Comparison.d (P.realSheaf k) Q n (primitive w c) = c := by
  funext t
  apply real_ext (P := P) (U := meet Q t) (k := k)
  intro a x ha hx
  change RealCech.ev (Comparison.d (P.realSheaf k) Q n (primitive w c)) t a x =
    RealCech.ev c t a x
  rw [RealCech.ev_diff _ t a x ha hx]
  have e (i : Fin (n+2)) := ev_primitive w c _ a x ha (meet_le Q i.succAbove t hx)
  simp only [e,Finset.smul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ w.ref.finsupport x, (w.normWeight j x : ℂ) • RealCech.ev c t a x := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← inserted c hc t a x ha hx j.1 (w.in_cover _ j hj),Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
    _ = _ := by
      rw [← Finset.sum_smul,← Complex.ofReal_sum,w.total,Complex.ofReal_one,one_smul]

end RealCech


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
