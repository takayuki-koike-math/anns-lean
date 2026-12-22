module

public import ANNS.ChapterIII.CupLogCoboundary

/-! # ANNS III.2, (202)–(203). Three edge integrals on the last face and a Čech integer on the first -/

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

namespace Diagram
variable (D : Diagram A Y) (C : P.LogCover) (η : ScalarForm A)

def logPeriods (p : ℕ) (t : Fin 2 → C.I) : Cochain Y ℂ p :=
  D.periods p (localProduct (C.edgeReal t) η)

theorem log_sum (z : Comparison.A (GX M ℤ) C.W 2)
    (he : cm C.W (incl M) 2 z = Comparison.d (scalars M) C.W 1 C.logs)
    (t : Fin 3 → C.I) (s : Y _⦋p⦌) (ht : Fits (D.param s) (meet C.W t))
    (u : ℤ) (hu : ∀ y,∀ hy : y ∈ simplex p,(z t).val ⟨D.param s y,ht hy⟩ = u) :
    D.logPeriods C η p ![t 1,t 2] s - D.logPeriods C η p ![t 0,t 2] s +
      D.logPeriods C η p ![t 0,t 1] s = (u : ℂ) * D.periods p η s := by
  let a := (C.chart (t 0)).cut (meet C.W t)
  have ha : Fits (D.param s) a.base := fun _ hx => ⟨C.subordinate _ (ht hx 0),ht hx⟩
  have e : a.base ≤ meet C.W t := (C.chart _).cut_in _
  have h (i : Fin 3) :
      D.periods p (localProduct (restrictEdge C t i) η) s =
        D.logPeriods C η p (t ∘ i.succAbove) s :=
    D.local_res s a ha e _ _ _
  have k := D.local_constant s a ha e (realSection C z t) η u (fun y hy => by
    rw [realSection_value,hu y hy])
  rw [← coboundary_three C z he,D.local_add s a ha e,D.local_sub s a ha e,
    h,h,h,face_triple_0,face_triple_1,face_triple_2] at k
  exact k

theorem log_front (c : D.Charted) (l : Y _⦋0⦌ → C.I) (d : D.Small C.W l)
    (z : Comparison.A (GX M ℤ) C.W 2)
    (he : cm C.W (incl M) 2 z = Comparison.d (scalars M) C.W 1 C.logs)
    (s : Y _⦋p+2⦌) :
    tripleTerm l (fun i j => D.logPeriods C η p ![i,j]) s =
      (d.readCech (G:=ℤ) 2 z (window 0 (by omega) s) : ℂ) * D.periods p η (Y.δ 0 (Y.δ 0 s)) := by
  let t := labels l (window 0 (m:=2) (by omega) s)
  have ht : Fits (D.param (Y.δ 0 (Y.δ 0 s))) (meet C.W t) :=
    D.face_fits (D.face_fits (d.front_fits s (by omega)) 0) 0
  have hx {y : ModelSpace p} (hy : y ∈ simplex p) :
      D.param (Y.δ 0 (Y.δ 0 s)) y ∈ D.param s '' simplex (p+2) := by
    refine ⟨_,face_mem _ 0 (face_mem _ 0 hy),?_⟩
    rw [D.faces _ 0 hy,Function.comp_apply,D.faces s 0 (face_mem _ 0 hy)]
    rfl
  have hh := D.log_sum C η z he t _ ht (d.readCech (G:=ℤ) 2 z (window 0 (by omega) s))
    (fun _ hy => (d.read_front c z s _ (hx hy) (ht hy)).symm)
  dsimp only [t] at hh
  rw [front_labels] at hh
  exact hh

end Diagram

end ANNS.ChapterIII.IntersectionCup
