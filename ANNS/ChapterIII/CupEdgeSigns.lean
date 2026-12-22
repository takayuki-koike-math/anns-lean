module

public import ANNS.ChapterIII.CupEdgeRead
public import ANNS.ChapterIII.CupEdgeRows

/-! # ANNS III.2, (202)–(203). Signed overlap formulas on edges and vertices. -/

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

namespace ComparisonData
variable (L : ComparisonData w z) {D : Diagram A Y} (c : D.Charted)

def one (i : I) : Cochain Y ℤ 1 := read c L.a ![i]

def two (i j : I) : Cochain Y ℤ 0 := read c L.b ![i,j]

theorem one_d (s : Y _⦋2⦌) (i : I) (h : Fits (D.param s) (B i)) :
    (D.ordinary c).read ℤ 2 w.val s = differential Y ℤ 1 (L.one c i) s := by
  have ht : Fits (D.param s) (meet B ![i]) := by
    intro y hy j
    fin_cases j
    exact h hy
  rw [one,← read_d c _ _ s ht,L.left,read,ANNS.Integral.CechSimplicial.value_of_mem _ _ _ _ _ (read_fits c _ _ ht)]
  rfl

theorem two_d (s : Y _⦋1⦌) (i j : I) (h : Fits (D.param s) (meet B ![i,j])) :
    L.one c i s - L.one c j s = differential Y ℤ 0 (L.two c i j) s := by
  have e := read_delta c L.a _ s h
  rw [L.middle,read_neg c _ _ s h,read_d c _ _ s h,Fin.sum_univ_two,
    show ![i,j] ∘ (0 : Fin 2).succAbove = ![j] by funext k; fin_cases k; rfl,
    show ![i,j] ∘ (1 : Fin 2).succAbove = ![i] by funext k; fin_cases k; rfl] at e
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_one_smul,← sub_eq_add_neg] at e
  exact (neg_inj.mp ((neg_sub _ _).trans e.symm))

theorem triple (s : Y _⦋0⦌) (i j k : I)
    (h : Fits (D.param s) (meet B ![i,j,k])) :
    L.two c j k s - L.two c i k s + L.two c i j s =
      read c (SingularEdge.embed B ℤ 2 z) ![i,j,k] s := by
  rw [← L.right,read_delta c _ _ s h,Fin.sum_univ_three,
    show ![i,j,k] ∘ (0 : Fin 3).succAbove = ![j,k] by funext x; fin_cases x <;> rfl,
    show ![i,j,k] ∘ (1 : Fin 3).succAbove = ![i,k] by funext x; fin_cases x <;> rfl,
    show ![i,j,k] ∘ (2 : Fin 3).succAbove = ![i,j] by funext x; fin_cases x <;> rfl]
  norm_num [two,sub_eq_add_neg]

end ComparisonData

end Edge


end ANNS.ChapterIII.IntersectionCup
