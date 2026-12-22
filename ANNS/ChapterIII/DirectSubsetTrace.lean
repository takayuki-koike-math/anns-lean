module

public import ANNS.ChapterIII.DirectAmbientTests
public import ANNS.ChapterIII.CurveRealProduct

/-! # ANNS III.2, (204). A trace on the ambient manifold obtained directly from a compact cycle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3660000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset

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
open Set Filter Function
open AnalyticGeometry AnalyticGeometry.Integration.Source
open AnalyticGeometry.Intersection
variable [T2Space X] [SecondCountableTopology X]
    (a : A.Pure n) (C : Centers A.manifold (chartDim a)) (K : CompactExhaustion X)
    {Z : Set A.object.space} (χ : Cutoff A.manifold (chartDim a) Z)
    (α : ChernProduct.ScalarForm A)

variable (T₀ : StrongDual ℂ (Source.Test A.manifold (chartDim a) C K (p*2)))
    (ht : IsIntegral A.manifold (chartDim a) C K Z p T₀)

include ht in
theorem independentTest (ha : AnalyticSubset A.object Z) {C' : Centers A.manifold (chartDim a)} {K' : CompactExhaustion X}
    {T' : StrongDual ℂ (Source.Test A.manifold (chartDim a) C' K' (p*2))}
    (ht' : IsIntegral A.manifold (chartDim a) C' K' Z p T')
    (χ' : Cutoff A.manifold (chartDim a) Z) :
    T₀ (scalarTest a C K χ α (p*2)) = T' (scalarTest a C' K' χ' α (p*2)) := by
  apply ht.toRegular.agree ht'.toRegular
  intro x hr
  have hx : x ∈ Z := by
    obtain ⟨z,_,rfl⟩ := hr
    exact (support_vanishing ha).le z.property
  rw [scalarTest_read a C K χ α (k := p*2) hx,scalarTest_read a C' K' χ' α (k := p*2) hx]

include ht in
theorem test_add (β : ChernProduct.ScalarForm A) :
    T₀ (scalarTest a C K χ (plus α β) (p*2)) =
      T₀ (scalarTest a C K χ α (p*2)) + T₀ (scalarTest a C K χ β (p*2)) := by
  rw [← map_add]
  apply ht.toRegular.coord_agree ht.toRegular
  intro x hx
  rw [RegularIntegration.coord_add,scalarTest_read a C K χ (plus α β) (k := p*2) hx,
    scalarTest_read a C K χ α (k := p*2) hx,scalarTest_read a C K χ β (k := p*2) hx,
    scalarAlt_add]

/-- Evaluation on a compact analytic subset is a trace for Chern products.
The Stokes equation only uses closedness of the current and the cutoff germ. -/
def directTrace (T : StrongDual ℂ (Source.Test A.manifold (chartDim a) C K (p.succ*2)))
    (hT : IsIntegral A.manifold (chartDim a) C K Z p.succ T) : ChernProduct.Trace A where
  eval u := T (scalarTest a C K χ u (p.succ*2))
  add u v := test_add a C K χ u T hT v
  stokes u := by
    exact hT.toRegular.cut_stokes χ (ambientScalar a C u (RegularIntegration.prior p))
      (ambientScalar a C u.exterior (p.succ*2)) fun x _ =>
        scalar_read_d a C u x (((chartDim a).coord x).map_source ((chartDim a).mem x))

theorem scalarTest_product (l : List (Factor A)) (he : l.length = p) :
    scalarTest a C K χ (product l) (p*2) =
      Cut A.manifold (chartDim a) C K χ (ambientForm a C (productCycle l he).val) := by
  rfl

end ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset


