module

public import ANNS.ChapterIII.CupChernStokes

/-! # ANNS III.2, (202)–(203). Vertex labels subordinate to an open cover -/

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

variable {I : Type} {l : Y _⦋0⦌ → I} {B : I → Opens M}

def labels (l : Y _⦋0⦌ → I) (s : Y _⦋p⦌) (i : Fin (p+1)) : I :=
  l (window i.val (by omega) s)

theorem labels_face (s : Y _⦋p+1⦌) (j : Fin (p+2)) :
    labels l (Y.δ j s) = labels l s ∘ j.succAbove := by
  funext i
  simp only [labels,Function.comp_apply]
  by_cases h : j.val ≤ i.val
  · rw [before_face _ _ h]
    congr 2
    rw [skip,ite_eq_left h]
  · rw [after_face _ _ (by omega)]
    congr 2
    rw [skip,ite_eq_right h]

theorem labels_front {r : ℕ} (e : 0+r ≤ p) (s : Y _⦋p⦌)
    (i : Fin (r+1)) :
    labels l (window 0 e s) i = labels l s (Fin.castLE (by omega) i) := by
  unfold labels
  rw [nested]
  simp only [zero_add,Fin.val_castLE]

namespace Diagram
variable (D : Diagram A Y)

/-- Every labelled vertex has a star inside its chosen open set. -/
def Small (B : I → Opens M) (l : Y _⦋0⦌ → I) : Prop :=
  ∀ {p : ℕ} (s : Y _⦋p⦌) (i : Fin (p+1)),Fits (D.param s) (B (labels l s i))

def Charted : Prop :=
  ∀ {p : ℕ} (s : Y _⦋p⦌),∃ a : (line A).Display,Fits (D.param s) a.base

theorem Small.first {D : Diagram A Y} (h : D.Small B l) (s : Y _⦋p⦌) :
    Fits (D.param s) (B (head l s)) := h s 0

theorem Small.fits {D : Diagram A Y} (h : D.Small B l) (s : Y _⦋p⦌) :
    Fits (D.param s) (meet B (labels l s)) := fun _ hx i => h s i hx

theorem continuous {s : Y _⦋p⦌} (c : D.Charted) :
    ContinuousOn (D.param s) (simplex p) := by
  obtain ⟨a,ha⟩ := c s
  obtain ⟨U,_,e,r,t⟩ := (D.smooth s).display _ ha
  have h := a.e.continuousOn_symm.comp (r.continuousOn.mono e)
    (show MapsTo (a.e ∘ D.param s) (simplex p) a.e.target from fun _ hx => (t (e hx)).1)
  exact h.congr fun _ hx => (a.e.left_inv (a.source (ha hx))).symm

end Diagram

end ANNS.ChapterIII.IntersectionCup
