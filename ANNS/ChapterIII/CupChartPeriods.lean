module

public import ANNS.ChapterIII.CupDisplayIntegral
public import ANNS.ChapterIII.CupPeriodFormula

/-! # ANNS III.2, (202)–(203). Stokes for an entire family of small simplices -/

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
variable {M : Type} [TopologicalSpace M] {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

variable {Y : SSet.{0}}

/-- The geometric data used by integration. Face compatibility is on the
closed simplex and does not depend on how the maps are extended past it. -/
structure Diagram (A : Atlas M) (Y : SSet.{0}) where
  param : {p : ℕ} → Y _⦋p⦌ → ModelSpace p → M
  smooth : ∀ {p : ℕ} (s : Y _⦋p⦌),InCharts A (param s)
  faces : ∀ {p : ℕ} (s : Y _⦋p+1⦌) (i : Fin (p+2)),
    EqOn (param (Y.δ i s)) (param s ∘ face p i) (simplex p)

namespace Diagram
variable (D : Diagram A Y)

def periods (p : ℕ) (η : P.BaseForm U) : Cochain Y ℂ p := fun x => period (D.param x) η

theorem face_fits {s : Y _⦋p+1⦌} (h : Fits (D.param s) U) (i : Fin (p+2)) :
    Fits (D.param (Y.δ i s)) U := by
  intro y hy
  rw [D.faces s i hy]
  exact h (face_mem p i hy)

theorem periods_eq (s : Y _⦋p⦌) (a : P.Inside U)
    (ha : Fits (D.param s) a.val.base) (η : P.BaseForm U) :
    D.periods p η s = localIntegral (a.val.e ∘ D.param s) (η.val a) :=
  period_eq (D.smooth s) a ha η

theorem periods_face (s : Y _⦋p+1⦌) (a : P.Inside U)
    (ha : Fits (D.param s) a.val.base) (η : P.BaseForm U) (i : Fin (p+2)) :
    D.periods p η (Y.δ i s) =
      localIntegral ((a.val.e ∘ D.param s) ∘ face p i) (η.val a) := by
  rw [D.periods_eq _ a (D.face_fits ha i)]
  exact localIntegral_eqOn (fun _ hx => congrArg a.val.e (D.faces s i hx)) _

theorem stokes (s : Y _⦋p+1⦌) (a : P.Inside U)
    (ha : Fits (D.param s) a.val.base) (η : P.BaseForm U) :
    D.periods (p+1) η.exterior s =
      differential Y ℂ p (D.periods p η) s := by
  rw [D.periods_eq _ a ha,differential_apply]
  refine (chart_stokes ((D.smooth s).display _ ha) (η.val a)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [D.periods_face s a ha]

end Diagram

end ANNS.ChapterIII.IntersectionCup
