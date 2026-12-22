module

public import ANNS.ChapterIII.OhsawaColumnLimit

/-! # ANNS III.2.196. Gluing weak limits over a countable cover. -/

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

variable {w : ℕ → P.CurrentForm ⊤ p q}

def ColumnLimit.localForm {T : DistributionColumn b.domain r} (h : ColumnLimit w b T) :
    P.CurrentForm b.base p q := by
  refine ⟨fun c => c.val.transformCurrent b c.property T,?_,?_⟩
  · intro a u ha hu e
    exact (a.transformCurrent_comp u b e hu T).symm
  · exact fun a ha => (h.change ha).typed

theorem ColumnLimit.local_eq {T : DistributionColumn b.domain r} (h : ColumnLimit w b T) :
    h.localForm.val ⟨b,le_rfl⟩ = T := b.transformCurrent_self T

theorem local_agrees {T : ∀ i, DistributionColumn (d i).domain r}
    (h : ∀ i, ColumnLimit w (d i) (T i)) :
    Display.Agrees (fun i => (d i).base) (fun i => (h i).localForm) := by
  intro i j
  apply CurrentForm.ext
  intro a ha l
  have s := (h i).change (a := a) (ha.trans inf_le_left)
  have t := (h j).change (a := a) (ha.trans inf_le_right)
  exact congrFun (s.unique t) l

theorem global_limit (cov : (⨆ i, (d i).base) = ⊤)
    (h : ∀ i, ∃ T, ColumnLimit w (d i) T) :
    ∃ u : P.CurrentForm ⊤ p q, ∀ i, ColumnLimit w (d i) (u.val ⟨d i,le_top⟩) := by
  choose T t using h
  obtain ⟨s,r,_⟩ := Display.glue _ _ (local_agrees t)
  refine ⟨P.restrictCurrent p q cov.ge s,?_⟩
  intro i
  have f := congrArg (fun v : P.CurrentForm (d i).base p q => v.val ⟨d i,le_rfl⟩) (r i)
  have e : (P.restrictCurrent p q cov.ge s).val ⟨d i,le_top⟩ = T i :=
    f.trans (t i).local_eq
  rw [e]
  exact t i

theorem control_global [Countable ι] (p q : ℕ) (cov : (⨆ i, (d i).base) = ⊤) :
    CountableControl (fun x y : ℕ → P.CurrentForm ⊤ p q =>
      ∃ u : P.CurrentForm ⊤ p q, ∀ i,
        ColumnLimit (seriesSum x y) (d i) (u.val ⟨d i,le_top⟩)) :=
  (control_all _ (fun i => control_column p q (d i))).imp (fun _ _ h => global_limit cov h)

end ANNS.ChapterIII.Ohsawa.ClosedRange
