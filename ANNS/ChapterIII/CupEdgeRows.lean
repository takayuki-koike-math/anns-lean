module

public import ANNS.ChapterIII.CupEdgePrimitive

/-! # ANNS III.2, (202)–(203). Three components of the total boundary. -/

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

open ExponentialSequence AnalyticGeometry

variable {K : Type} {f : K → Factor A}

open HodgeVolume

variable {T : Type} [Fintype T]

open ANNS.SmallSingular (singular)
variable {I : Type} {B : I → Opens M} {l : Y _⦋0⦌ → I}

open SingularEdge (Terms piece patches)
open ANNS.Integral
open ANNS.Integral.FirstQuadrant (single single_left single_same)
namespace Edge
variable {z : Comparison.A (GX M ℤ) B 2}
    {w : Z (singular M) ℤ 2}

/-- The sign on the mixed term is the vertical sign in column one. -/
structure ComparisonData (w : Z (singular M) ℤ 2)
    (z : Comparison.A (GX M ℤ) B 2) where
  a : Terms (patches B) ℤ 0 1
  b : Terms (patches B) ℤ 1 0
  left : ANNS.Integral.CechSimplicial.differential (patches B) ℤ 1 0 a =
    ANNS.Integral.CechSimplicial.augmentation (patches B) ℤ 2 (restricted B w).val
  middle : ANNS.Integral.CechSimplicial.coboundary (patches B) ℤ 1 0 a =
    -ANNS.Integral.CechSimplicial.differential (patches B) ℤ 0 1 b
  right : ANNS.Integral.CechSimplicial.coboundary (patches B) ℤ 0 1 b = SingularEdge.embed B ℤ 2 z

theorem representatives {hb : iSup B = ⊤} {hz : Comparison.d (GX M ℤ) B 2 z = 0}
    (e : Represents hb hz w) : Nonempty (ComparisonData w z) := by
  obtain ⟨x,hx⟩ := primitive e
  refine ⟨x 0 1,-x 1 0,?_,?_,?_⟩
  · have h := congrFun (congrFun hx 0) 2
    rw [ANNS.Integral.FirstQuadrant.Diagram.d_apply,ANNS.Integral.FirstQuadrant.Diagram.h_zero,zero_add,Pi.sub_apply,Pi.sub_apply,
      single_same,single_left _ (show (0:ℕ) ≠ 2 by decide),sub_zero] at h
    change (-1 : ℤ)^0 • ANNS.Integral.CechSimplicial.differential (patches B) ℤ 1 0 (x 0 1) = _ at h
    rwa [pow_zero,one_smul] at h
  · have h := congrFun (congrFun hx 1) 1
    rw [ANNS.Integral.FirstQuadrant.Diagram.d_apply,Pi.sub_apply,Pi.sub_apply,single_left _ (show (1:ℕ) ≠ 0 by decide),
      single_left _ (show (1:ℕ) ≠ 2 by decide),sub_self] at h
    change ANNS.Integral.CechSimplicial.coboundary (patches B) ℤ 1 0 (x 0 1) +
      (-1 : ℤ)^1 • ANNS.Integral.CechSimplicial.differential (patches B) ℤ 0 1 (x 1 0) = 0 at h
    rw [pow_one,neg_one_smul,← sub_eq_add_neg] at h
    rw [map_neg,neg_neg]
    exact sub_eq_zero.mp h
  · have h := congrFun (congrFun hx 2) 0
    rw [ANNS.Integral.FirstQuadrant.Diagram.d_apply,ANNS.Integral.FirstQuadrant.Diagram.v_zero,add_zero,Pi.sub_apply,Pi.sub_apply,
      single_same,single_left _ (show (2:ℕ) ≠ 0 by decide),zero_sub] at h
    rw [map_neg]
    exact neg_eq_iff_eq_neg.mpr h

end Edge


end ANNS.ChapterIII.IntersectionCup
