module

public import ANNS.ChapterIII.CupEdgeSigns
public import ANNS.ChapterIII.CupEdgeAtVertex

/-! # ANNS III.2, (202)–(203). II.3.81 on sufficiently small simplices, with integral coefficients. -/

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

variable {D : Diagram A Y} (c : D.Charted) (d : D.Small B l)

theorem triple_labels (l : Y _⦋0⦌ → I) (s : Y _⦋2⦌) :
    labels l s = ![head l s,head l (Y.δ 0 s),head l (Y.δ 0 (Y.δ 0 s))] := by
  have h := front_labels (p:=0) (l:=l) s
  rwa [window_full] at h

theorem transgress (L : ComparisonData w z) :
    (D.ordinary c).read ℤ 2 w.val - d.readCech 2 z =
      differential Y ℤ 1 (select l (L.one c) - edgeTerm l (L.two c)) := by
  have he : d.readCech 2 z = tripleTerm l (L.two c) := by
    funext s
    rw [← last_value c d z s,triple_labels]
    have hl := last_fits d s
    rw [triple_labels] at hl
    exact (L.triple c _ _ _ _ hl).symm
  rw [he]
  refine transgression l _ _ _ (fun s => L.one_d c s _ (d.first s)) ?_
  intro s
  apply L.two_d
  intro x hx i
  fin_cases i
  · exact D.face_fits (d.first s) 0 hx
  · exact d.first (Y.δ 0 s) hx

theorem pull_read {hb : iSup B = ⊤} {hz : Comparison.d (GX M ℤ) B 2 z = 0}
    (e : Represents hb hz w) :
    (D.ordinary c).pull ℤ 2 (proj _ ℤ 2 w) =
      proj Y ℤ 2 (d.readZ c z hz) := by
  obtain ⟨L⟩ := representatives e
  rw [FaceMap.pull_proj]
  apply (Submodule.Quotient.eq _).mpr
  exact ⟨_,Subtype.ext (transgress c d L).symm⟩

theorem small_comparison (hb : iSup B = ⊤) (hz : Comparison.d (GX M ℤ) B 2 z = 0) :
    (D.ordinary c).pull ℤ 2 ((ordinaryCohomologyEquiv (singular M) ℤ 2).symm
      (SingularEdge.toSingular hb ℤ 2 (Comparison.cl z hz))) =
        proj Y ℤ 2 (d.readZ c z hz) := by
  obtain ⟨w,h⟩ := SingularEdge.ordinary_rep (SingularEdge.toSingular hb ℤ 2 (Comparison.cl z hz))
  rw [← h,SingularEdge.ordinaryClass,LinearEquiv.symm_apply_apply]
  exact pull_read c d (hb:=hb) (hz:=hz) (w:=w) h

end Edge


end ANNS.ChapterIII.IntersectionCup
