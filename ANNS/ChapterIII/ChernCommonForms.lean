module

public import ANNS.ChapterIII.CompactDivisorIntegral
public import ANNS.ChapterIII.ChernRealPrimitive
public import ANNS.ChapterIII.LocalAnticommute

/-! # ANNS III.2.146, (202)–(204). One common space of scalar forms for different line bundles -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.ChernProduct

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

abbrev ScalarForm (A : Atlas X) := (line A).BaseForm ⊤

def inFrames (P : Presentation A V 1) (η : ScalarForm A) : P.BaseForm ⊤ where
  val a := read (sameChart a.val) η
  change a b _ _ e := η.change (sameChart a) (sameChart b) le_top le_top e

theorem inFrames_closed {η : ScalarForm A} (he : ClosedTest η) :
    ClosedTest (inFrames P η) := fun a => he (sameChart a)

def common (u : P.RealForms ⊤ k) : ScalarForm A := (line A).asBase (transfer P k u)

theorem common_read (a : P.Display) (u : P.RealForms ⊤ k) :
    read (sameChart a) (common u) = read a (P.asBase u) :=
  transfer_read a u

theorem common_closed (u : P.ClosedReal ⊤ k) : ClosedTest (common u.val) :=
  closed_real (P := line A) (k := k) ⟨transfer P k u.val,LinearMap.mem_ker.mpr (by
    rw [← transfer_d,LinearMap.mem_ker.mp u.property,map_zero])⟩

def curvature (h : P.Metric) : ScalarForm A := common (h.chernReal ⊤)

theorem curvature_closed (h : P.Metric) : ClosedTest (curvature h) :=
  common_closed (h.chernCocycle ⊤)

theorem curvature_type (h : P.Metric) (a : (line A).Display) :
    read a (curvature h) ∈ degree a.domain 1 1 := transfer_typed h a

theorem value_wedge {b : A.Pure n} (G : Fundamental.Metric b)
    (v : P.RealForms ⊤ k) (η : ScalarForm A) (x : X) :
    Hodge.value G (wedge (P.asBase v) (inFrames P η)) x =
      Hodge.value G (wedge (common v) η) x := by
  obtain ⟨a,hx⟩ := P.displays_cover x
  rw [Hodge.value_eq G _ ⟨a,le_top⟩ hx,Hodge.value_eq G _ ⟨sameChart a,le_top⟩ hx]
  exact congrArg (fun t : Local a.domain => Hodge.quotient ((a.baseMetric G).m (a.e x))
    (evaluate a.domain (a.e x) (t * (show Local a.domain from read (sameChart a) η)))) (common_read a v).symm

end ANNS.ChapterIII.ComplexGeometry.ChernProduct