module

public import ANNS.ChapterIII.ChernIntersectionProduct

/-! # ANNS III.2, (203)–(204). The product is a closed real differential form -/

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

variable (l : List (Factor A))

theorem product_type (a : (line A).Display) :
    Pairing.read a (product l) ∈ degree a.domain l.length l.length := by
  induction l with
  | nil =>
    have h : (1 : Local a.domain) ∈ degree a.domain 0 0 := by
      simpa only [map_one] using scalar_degree (1 : Scalar a.domain)
    exact h
  | cons v l ih =>
    rw [List.length_cons,add_comm l.length]
    exact wedge_degree (curvature_type v.metric a) ih

theorem product_real (a : (line A).Display) :
    cbar a.domain (Pairing.read a (product l)) = Pairing.read a (product l) := by
  induction l with
  | nil => exact map_one _
  | cons v l ih =>
    change cbar a.domain (Pairing.read a (ChernProduct.curvature v.metric) *
      Pairing.read a (product l)) = _
    have h : cbar a.domain (Pairing.read a (ChernProduct.curvature v.metric)) =
        Pairing.read a (ChernProduct.curvature v.metric) :=
      ((cycle v).val.property.2 ⟨a,le_top⟩).2
    rw [map_mul,h,ih]
    rfl

def productForm (he : l.length = k) : (line A).RealForms ⊤ (k*2) :=
  ⟨(product l).val,(product l).change,fun a =>
    ⟨total_mem (product_type l a.val) (by omega),product_real l a.val⟩⟩

def productCycle (he : l.length = k) : (line A).ClosedReal ⊤ (k*2) :=
  ⟨productForm l he,LinearMap.mem_ker.mpr (by
    apply Subtype.ext
    funext a
    exact product_closed l a.val)⟩

theorem product_asBase (he : l.length = k) :
    (line A).asBase (productCycle l he).val = product l := rfl


end ANNS.ChapterIII.ComplexGeometry.CurveMass