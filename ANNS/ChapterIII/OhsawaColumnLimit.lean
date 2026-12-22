module

public import ANNS.ChapterIII.OhsawaFieldSeries
public import ANNS.ChapterIII.CurrentFormGluing

/-! # ANNS III.2.196. Coordinate invariance of the weak limit of a column of currents. -/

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

structure ColumnLimit (w : ℕ → P.CurrentForm ⊤ p q) (a : P.Display)
    (T : DistributionColumn a.domain r) : Prop where
  typed (j : Fin r) : T j ∈ Bidegree.forms (Current a.domain) a.dim p q
  tends (j : Fin r) : WeakField (fun i => (w i).val ⟨a,le_top⟩ j) (T j)

def columnEntry (p q : ℕ) (a : P.Display) (j : Fin r) :
    P.CurrentForm ⊤ p q →ₗ[ℂ] Bidegree.Field (Current a.domain) a.dim where
  toFun w := w.val ⟨a,le_top⟩ j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem control_column (p q : ℕ) (a : P.Display) :
    CountableControl (fun x y : ℕ → P.CurrentForm ⊤ p q =>
      ∃ T, ColumnLimit (seriesSum x y) a T) := by
  have h := control_all _ (fun j => control_field (columnEntry p q a j)
    (fun u => u.degree a le_top j))
  apply h.imp
  intro x y b
  choose T d t using b
  exact ⟨T,d,t⟩

variable {w : ℕ → P.CurrentForm ⊤ p q}

theorem ColumnLimit.unique {S T : DistributionColumn a.domain r}
    (s : ColumnLimit w a S) (t : ColumnLimit w a T) : S = T :=
  funext fun j => (s.tends j).unique (t.tends j)

theorem ColumnLimit.change {T : DistributionColumn b.domain r} (t : ColumnLimit w b T)
    (e : a.base ≤ b.base) : ColumnLimit w a (a.transformCurrent b e T) := by
  refine ⟨a.transformCurrent_degree b e t.typed,?_⟩
  intro j η
  simp only [CurrentForm.change _ a b le_top le_top e,Display.transformCurrent_action]
  exact tendsto_finsetSum _ (fun i _ => t.tends i _)

end ANNS.ChapterIII.Ohsawa.ClosedRange
