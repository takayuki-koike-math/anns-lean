module

public import ANNS.ChapterIII.OhsawaGlobalLimit

/-! # ANNS III.2.196. The weak summability condition for d-bar on global currents. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {Ω : Opens (H n)}
open LocalDolbeault
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H r) V)]
variable {P : Presentation A V r} {a b : P.Display}
variable {ι : Type} {d : ι → P.Display}

structure ColumnTest (d : ι → P.Display) where
  i : ι
  j : Fin r
  η : Bidegree.Field (Test (d i).domain) (d i).dim

def observe (p q : ℕ) (d : ι → P.Display) (c : ColumnTest d) :
    P.CurrentForm ⊤ p q →ₗ[ℂ] ℂ :=
  ((Bidegree.action (d c.i).domain).flip c.η).comp (columnEntry p q (d c.i) c.j)

theorem separates (p q : ℕ) (cov : (⨆ i, (d i).base) = ⊤) :
    Separating (observe p q d) := by
  intro x y h
  have s (i) : x.val ⟨d i,le_top⟩ = y.val ⟨d i,le_top⟩ :=
    funext fun j => action_ext fun _ _ => h ⟨i,j,_⟩
  apply CurrentForm.ext
  intro a ha j
  have e : a.base ≤ ⨆ i, (d i).base := ha.trans cov.ge
  refine congrFun (a.local_column_ext (fun i => (d i).base) e ?_ :
    x.val ⟨a,ha⟩ = y.val ⟨a,ha⟩) j
  intro i
  rw [← CurrentForm.change x _ a le_top ha (a.cut_le (d i).base),
    ← CurrentForm.change y _ a le_top ha (a.cut_le (d i).base),
    CurrentForm.change x _ (d i) le_top le_top (a.cut_in (d i).base),
    CurrentForm.change y _ (d i) le_top le_top (a.cut_in (d i).base),s i]

theorem weak_sums [Countable ι] (p q : ℕ) (cov : (⨆ i, (d i).base) = ⊤) :
    WeakSums (P.currentDbar ⊤ p q) (observe p (q+1) d) := by
  obtain ⟨B,c,t⟩ := control_global p q cov
  refine ⟨B,c,?_⟩
  intro x y k
  obtain ⟨u,h⟩ := t x y k
  refine ⟨u,?_⟩
  rintro ⟨i,j,η⟩
  exact ((h i).tends j).derivative
    (fun m => CurrentForm.degree (seriesSum x y m) _ le_top j) ((h i).typed j) η

end ANNS.ChapterIII.Ohsawa.ClosedRange
