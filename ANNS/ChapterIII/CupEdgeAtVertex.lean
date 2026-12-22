module

public import ANNS.ChapterIII.CupEdgeRead

/-! # ANNS III.2, (202)–(203). Evaluation of a locally constant cocycle at the final vertex. -/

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

theorem embed_at (t : Fin 3 → I) (s : Y _⦋0⦌) (h : Fits (D.param s) (meet B t)) :
    read c (SingularEdge.embed B ℤ 2 z) t s =
      (z t).val ⟨D.param s 0,h (origin_mem 0)⟩ := by
  rw [read,ANNS.Integral.CechSimplicial.value_of_mem _ _ _ _ _ (read_fits c _ _ h)]
  exact congrArg (z t).val (Subtype.ext (D.ordinary_vertex c s))

theorem last_fits (d : D.Small B l) (s : Y _⦋2⦌) :
    Fits (D.param (Y.δ 0 (Y.δ 0 s))) (meet B (labels l s)) :=
  D.face_fits (D.face_fits (d.fits s) _) _

theorem last_value (z : Comparison.A (GX M ℤ) B 2) (s : Y _⦋2⦌) :
    read c (SingularEdge.embed B ℤ 2 z) (labels l s) (Y.δ 0 (Y.δ 0 s)) =
      d.readCech 2 z s := by
  rw [embed_at c _ _ (last_fits d s)]
  let y := face 1 0 (face 0 0 0)
  have hy : y ∈ simplex 2 := face_mem _ _ (face_mem _ _ (origin_mem 0))
  rw [d.read_at c z s hy]
  apply congrArg (z _).val
  apply Subtype.ext
  exact (D.faces _ _ (origin_mem 0)).trans (D.faces _ _ (face_mem _ _ (origin_mem 0)))

end Edge


end ANNS.ChapterIII.IntersectionCup
