module

public import ANNS.ChapterIII.SubsetPullClass
public import ANNS.ChapterIII.DivisorGeometricProduct
public import ANNS.ChapterIII.CurveAlongIntegral
public import ANNS.ChapterIII.IntersectionTrace

/-! # ANNS III.2, after (204). Geometric interpretation on a compact analytic subset -/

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
variable {X : TopCat.{0}} {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

open AnalyticGeometry Integration.Source Integration.Restriction Atlas.Paired
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] OrderedCech.has_ext

namespace OnSubset
open AnalyticGeometry.Intersection
variable [T2Space X] [SecondCountableTopology X]
    (a : A.Pure n) (C : Centers A.manifold (chartDim a)) (K : CompactExhaustion X)
    {Z : Set A.object.space} (ha : AnalyticSubset A.object Z) (hc : IsCompact Z)
    (s : Source A.object Z) (b : s.smooth.chart.atlas.Pure p)

/-- The integration functional of the smooth model of a compact analytic subset. -/
def functional (ha : AnalyticSubset A.object Z) (hc : IsCompact Z)
    (s : Source A.object Z) (b : s.smooth.chart.atlas.Pure p) : ChernProduct.Trace s.smooth.chart.atlas := by
  let _ := s.smooth.hausdorff
  let _ := s.smooth.countable
  let _ := compact_up s ha hc
  let _ : MeasurableSpace s.domain.space := borel _
  let _ : BorelSpace s.domain.space := ⟨rfl⟩
  exact Trace.manifold (Tangent.Hermitian.choose b)

def number (l : List (Factor A)) : ℂ :=
  value (regular s) (functional ha hc s b) l

theorem geometric (l : List (Factor A)) (he : l.length = p) :
    s.along A.manifold (chartDim a) b C (ambientForm a C (productCycle l he).val)
      (compact_trace A.manifold (chartDim a) C hc _) = number ha hc s b l := by
  subst p
  let _ := s.smooth.hausdorff
  let _ := s.smooth.countable
  let _ := compact_up s ha hc
  let _ : MeasurableSpace s.domain.space := borel _
  let _ : BorelSpace s.domain.space := ⟨rfl⟩
  exact along_integral a C s b _ (Tangent.Hermitian.choose b) ha _

theorem test (l : List (Factor A)) (he : l.length = p)
    {T₀ : StrongDual ℂ (Source.Test A.manifold (chartDim a) C K (p*2))}
    (ht : IsIntegral A.manifold (chartDim a) C K Z p T₀)
    (t : Source.Test A.manifold (chartDim a) C K (p*2))
    (heq : ∀ x ∈ Z,field A.manifold (chartDim a) C t.val x =
      field A.manifold (chartDim a) C (ambientForm a C (productCycle l he).val) x) :
    T₀ t = number ha hc s b l := by
  rw [ht.eq_current s b,← geometric a C ha hc s b l he]
  exact (s.along_eq_current _ _ _ _ _ _ _ ha t (fun x hx => (heq x hx).symm)).symm

theorem cutoff (l : List (Factor A)) (he : l.length = p)
    (χ : Cutoff A.manifold (chartDim a) Z) :
    s.current A.manifold (chartDim a) b C K
      (Cut A.manifold (chartDim a) C K χ (ambientForm a C (productCycle l he).val)) =
        number ha hc s b l :=
  (s.along_eq_current A.manifold (chartDim a) b C K _ _ ha _
    (fun _ hx => (cut_near _ _ _ _ _ _ hx).self_of_nhds.symm)).symm.trans
      (geometric a C ha hc s b l he)

include a in
theorem independent (s' : Source A.object Z) (b' : s'.smooth.chart.atlas.Pure p)
    (l : List (Factor A)) (he : l.length = p) :
    number ha hc s b l = number ha hc s' b' l := by
  let c := centers A.manifold (chartDim a)
  let k := exhaustion A.manifold (chartDim a)
  obtain ⟨χ⟩ := exists_cutoff A.manifold (chartDim a) hc
  rw [← cutoff a c k ha hc s b l he χ,← cutoff a c k ha hc s' b' l he χ,
    s.current_unique A.manifold (chartDim a) b c k s' b']

end OnSubset


end ANNS.ChapterIII.ComplexGeometry.CurveMass