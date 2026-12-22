module

public import ANNS.ChapterIII.CurveCurvatureMass

/-! # ANNS III.2.142, (198)–(199). Integration factors through the real de Rham class on every compact curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveMass

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {b : A.Pure 1} (G : Fundamental.Metric b)

theorem integral_as_base (v : P.ClosedReal ⊤ 2) :
    Hodge.integral G (P.asBase v.val) = (Trace.manifold G).evalTwo (ChernProduct.unitForm A)
      (pullCycle (F := 𝟙 (TopCat.of X)) P (line A) (Atlas.identity A) ⊤ 2 v) := by
  have he : wedge (P.asBase v.val) (inFrames P (ChernProduct.unitForm A)) = P.asBase v.val := by
    have ht : (wedge (P.asBase v.val) (inFrames P (ChernProduct.unitForm A))).val =
        (P.asBase v.val).val := funext fun a => mul_one ((P.asBase v.val).val a)
    exact (show ∀ u v : P.BaseForm ⊤,u.val = v.val → u = v from by
      rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl) _ _ ht
  rw [← he]
  exact integral_congr_ae (Eventually.of_forall (value_wedge G v.val (ChernProduct.unitForm A)))

theorem integral_same_class (v w : P.ClosedReal ⊤ 2)
    (he : P.drClass ⊤ 2 v = P.drClass ⊤ 2 w) :
    Hodge.integral G (P.asBase v.val) = Hodge.integral G (P.asBase w.val) := by
  rw [integral_as_base G v,integral_as_base G w]
  apply Trace.evalTwo_congr _ _ unit_closed
  exact congrArg (P.pullDR (F:=𝟙 (TopCat.of X)) (line A) (Atlas.identity A) ⊤ 2) he

theorem integral_chern [ConnectedSpace X] [SecondCountableTopology X]
    (L : HolBundle.Object A 1) (g : L.data.Metric) :
    Hodge.integral G (L.data.asBase (g.chernReal ⊤)) =
      (AnalyticGeometry.CurveIndex.algebraicDegree b (Line.cl L) : ℂ) :=
  (integral_as_base G (g.chernCocycle ⊤)).trans (trace_degree G ⟨L,g⟩)


end ANNS.ChapterIII.ComplexGeometry.CurveMass