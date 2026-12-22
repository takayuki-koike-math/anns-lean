module

public import ANNS.ChapterIII.CupLogPeriod

/-! # ANNS III.2, (202)–(203). Descent for the actual curvature product, with no comparison hypothesis -/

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
variable (D : Diagram A Y) (C : P.LogCover) (h : P.Metric) {η : ScalarForm A}

theorem chern_step (c : D.Charted) {I : Type} (l : Y _⦋0⦌ → I)
    (j : I → C.I) (d : D.Small C.W (j ∘ l))
    (z : Comparison.A (GX M ℤ) C.W 2) (hz : Comparison.d (GX M ℤ) C.W 2 z = 0)
    (he : cm C.W (incl M) 2 z = Comparison.d (scalars M) C.W 1 C.logs)
    (hd : ClosedTest η) (p : ℕ) :
    Descent l (d.readZ c z hz) (D.periods (p+2) (wedge (curvature h) η)) (D.periods p η) := by
  refine ⟨fun i => D.periods (p+1) (localProduct (C.primitive h (j i)) η),
    fun u v => D.logPeriods C η p ![j u,j v],?_,?_,?_⟩
  · exact fun s => D.chern_stokes C h hd s _ (d.first s)
  · intro s
    let t := ![head (j ∘ l) s,head (j ∘ l) (Y.δ 0 s)]
    have ht : Fits (D.param (Y.δ 0 s)) (C.pair t) := by
      intro x hx i
      fin_cases i
      · exact D.face_fits (d.first s) 0 hx
      · exact d.first _ hx
    exact D.edge_stokes C h hd _ t ht
  · exact fun s => D.log_front C η c (j ∘ l) d z he s

theorem zero_value {n : ℕ} (v : Fin 0 → H n) :
    Frame.realize 0 (1 : Alg n) v = 1 := by
  rw [Frame.realize_apply]
  let u : Fin 0 → Letters n := Fin.elim0
  rw [← ExteriorAlgebra.ιMulti_zero_apply (R:=ℂ) u,Frame.evaluate_det,Matrix.det_isEmpty]

theorem periods_one (c : D.Charted) (x : Y _⦋0⦌) :
    D.periods 0 (ChernProduct.unitForm A) x = 1 := by
  obtain ⟨a,ha⟩ := c x
  rw [D.periods_eq x ⟨a,le_top⟩ ha,localIntegral,zero_simplex_integral]
  have h : a.e (D.param x default) ∈ a.domain :=
    a.to_domain (ha (by simp [simplex_zero_univ]))
  have he : Bidegree.evaluate a.domain (a.e (D.param x default)) (1 : Local a.domain) = 1 :=
    map_one (Connection.ev ⟨_,h⟩)
  change Frame.realize 0 (Bidegree.evaluate a.domain (a.e (D.param x default)) 1) (vectors (a.e ∘ D.param x) default) = 1
  rw [he,zero_value]

end Diagram

end ANNS.ChapterIII.IntersectionCup
