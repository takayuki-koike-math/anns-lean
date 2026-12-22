module

public import ANNS.ChapterIII.CupConstantPeriod

/-! # ANNS III.2, (202)–(203). The integer Čech cocycle as a signed sum of the three edges -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Bundle
open ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open scoped Bundle Manifold
variable {M : TopCat.{0}} {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

variable {Y : SSet.{0}}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Matrix
attribute [local instance] OrderedCech.has_ext

open ExponentialSequence
variable (C : P.LogCover)

def restrictEdge (t : Fin 3 → C.I) (i : Fin 3) : P.RealForms (meet C.W t) 0 :=
  P.realRes 0 (meet_le C.W i.succAbove t) (C.edgeReal (t ∘ i.succAbove))

def realSection (z : Comparison.A (GX M ℤ) C.W 2)
    (t : Fin 3 → C.I) : RealSections (meet C.W t) :=
  cm C.W (integersReal M) 2 z t

theorem coboundary_three (z : Comparison.A (GX M ℤ) C.W 2)
    (he : cm C.W (incl M) 2 z = Comparison.d (scalars M) C.W 1 C.logs)
    (t : Fin 3 → C.I) :
    restrictEdge C t 0 - restrictEdge C t 1 + restrictEdge C t 2 =
      P.constantZero _ (realSection C z t) := by
  have h := congrFun (C.second_lift z he) t
  rw [coboundary_apply,Fin.sum_univ_three] at h
  simp only [Fin.val_zero,Fin.val_one,show (-1 : ℤ)^(2 : Fin 3).val = 1 by decide,pow_zero,
    pow_one,one_smul,neg_one_smul,← sub_eq_add_neg] at h
  exact h.symm

theorem realSection_value (z : Comparison.A (GX M ℤ) C.W 2)
    (t : Fin 3 → C.I) (x : meet C.W t) :
    (realSection C z t).val x = ((z t).val x : ℝ) := rfl

theorem face_triple_0 (t : Fin 3 → C.I) :
    t ∘ (0 : Fin 3).succAbove = ![t 1,t 2] := by funext i; fin_cases i <;> rfl

theorem face_triple_1 (t : Fin 3 → C.I) :
    t ∘ (1 : Fin 3).succAbove = ![t 0,t 2] := by funext i; fin_cases i <;> rfl

theorem face_triple_2 (t : Fin 3 → C.I) :
    t ∘ (2 : Fin 3).succAbove = ![t 0,t 1] := by funext i; fin_cases i <;> rfl

end ANNS.ChapterIII.IntersectionCup
