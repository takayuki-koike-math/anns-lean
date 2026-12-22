module

public import ANNS.ChapterIII.CupEdgePrimitive
public import ANNS.ChapterIII.CupSingularCells
public import ANNS.ChapterI.IntegralCechSimplicialEvaluation

/-! # ANNS III.2, (202)–(203). Evaluation on singular simplices in open intersections. -/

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

variable {D : Diagram A Y} (c : D.Charted)

def read (a : Terms (patches B) ℤ q p) (t : Fin (q+1) → I) : Cochain Y ℤ p :=
  fun s => ANNS.Integral.CechSimplicial.value (patches B) ℤ a t ((D.ordinary c).app s)

theorem read_fits (s : Y _⦋p⦌) (t : Fin (q+1) → I) (h : Fits (D.param s) (meet B t)) :
    (D.ordinary c).app s ∈ (ANNS.Integral.CechSimplicial.intersection (patches B) t).obj _ :=
  (SingularEdge.mem_piece t _).mpr fun x => h (fromStandard p x.down).property

theorem read_d (a : Terms (patches B) ℤ q p) (t : Fin (q+1) → I)
    (s : Y _⦋p+1⦌) (h : Fits (D.param s) (meet B t)) :
    read c (ANNS.Integral.CechSimplicial.differential (patches B) ℤ p q a) t s =
      differential Y ℤ p (read c a t) s := by
  rw [read,ANNS.Integral.CechSimplicial.value_of_mem _ _ _ _ _ (read_fits c s t h),ANNS.Integral.CechSimplicial.differential_apply,
    differential_apply,differential_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [read,ANNS.Integral.CechSimplicial.value_of_mem _ _ _ _ _ (read_fits c _ _ (D.face_fits h i))]
  exact congrArg ((-1 : ℤ)^i.val • ·) (congrArg (a t) (Subtype.ext
    ((D.ordinary c).face s i).symm))

theorem read_delta (a : Terms (patches B) ℤ q p) (t : Fin (q+2) → I)
    (s : Y _⦋p⦌) (h : Fits (D.param s) (meet B t)) :
    read c (ANNS.Integral.CechSimplicial.coboundary (patches B) ℤ p q a) t s =
      ∑ i : Fin (q+2),(-1 : ℤ)^i.val • read c a (t ∘ i.succAbove) s :=
  ANNS.Integral.CechSimplicial.coboundary_value _ _ p q a t _ (read_fits c s t h)

theorem read_neg (a : Terms (patches B) ℤ q p) (t : Fin (q+1) → I)
    (s : Y _⦋p⦌) (h : Fits (D.param s) (meet B t)) :
    read c (-a) t s = -read c a t s := by
  unfold read
  rw [ANNS.Integral.CechSimplicial.value_of_mem _ _ _ _ _ (read_fits c _ _ h),
    ANNS.Integral.CechSimplicial.value_of_mem _ _ _ _ _ (read_fits c _ _ h)]
  rfl

end Edge


end ANNS.ChapterIII.IntersectionCup
