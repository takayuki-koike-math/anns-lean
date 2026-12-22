module

public import ANNS.ChapterIII.CupCechRead

/-! # ANNS III.2, (202)–(203). Locally constant coefficients on overlapping front and back faces -/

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

theorem front_labels (s : Y _⦋p+2⦌) :
    labels l (window 0 (m:=2) (by omega) s) =
      ![head l s,head l (Y.δ 0 s),head l (Y.δ 0 (Y.δ 0 s))] := by
  funext i
  rw [labels_front]
  fin_cases i
  · rfl
  · change _ = l (window 0 (by omega) (Y.δ 0 s))
    rw [before_face _ _ (by simp)]
    rfl
  · change _ = l (window 0 (by omega) (Y.δ 0 (Y.δ 0 s)))
    rw [before_face _ _ (by simp),before_face _ _ (by simp)]
    rfl

namespace Diagram
variable (D : Diagram A Y)

theorem front_subset (s : Y _⦋p⦌) (e : 0+q ≤ p) :
    D.param (window 0 e s) '' simplex q ⊆ D.param s '' simplex p := by
  induction p with
  | zero =>
    have : q = 0 := by omega
    subst q
    rw [window_full]
  | succ p ih =>
    by_cases t : q = p+1
    · subst q
      rw [window_full]
    have h : 0+q ≤ p := by omega
    apply Subset.trans _ (show D.param (Y.δ (Fin.last (p+1)) s) '' simplex p ⊆
        D.param s '' simplex (p+1) from ?_)
    · have a := ih (Y.δ (Fin.last (p+1)) s) h
      rw [after_face _ _ (by simp; omega)] at a
      exact a
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨_,face_mem p _ hy,(D.faces s _ hy).symm⟩

namespace Small
variable {D} (d : D.Small B l)

include d in
theorem front_fits (s : Y _⦋p⦌) (e : 0+q ≤ p) :
    Fits (D.param s) (meet B (labels l (window 0 e s))) := by
  intro x hx i
  rw [labels_front]
  exact d s _ hx

theorem read_front (c : D.Charted) (z : Comparison.A (GX M ℤ) B q)
    (s : Y _⦋p⦌) (e : 0+q ≤ p) {x : M} (hx : x ∈ D.param s '' simplex p)
    (h : x ∈ meet B (labels l (window 0 e s))) :
    d.readCech q z (window 0 e s) =
      (z (labels l (window 0 e s))).val ⟨x,h⟩ := by
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨u,hu,he⟩ := D.front_subset s e ⟨_,origin_mem _,rfl⟩
  exact (cech_congr z rfl _ _ he.symm).trans (constant_on c s _ (d.front_fits s e) hu hy)

end Small
end Diagram

end ANNS.ChapterIII.IntersectionCup
