module

public import ANNS.ChapterIII.DivisorGeometricAssembly
public import ANNS.ChapterIII.IntersectionExactCut
public import ANNS.ChapterIII.ChernDivisorSymmetry

/-! # ANNS III.2.139, (195), (201). Equality of the geometric and distributional pairings -/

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

open AnalyticGeometry AnalyticGeometry.Integration.DivisorCurrent Source
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] OrderedCech.has_ext
variable [T2Space X] [SecondCountableTopology X]
    (D : Weil.Divisor A.object) (b : A.Pure n)

variable (C : Centers A.manifold (chartDim b)) (K : CompactExhaustion X)
    {T₀ : StrongDual ℂ (Source.Test A.manifold (chartDim b) C K ((n-1)*2))}
    (ht : IsDivisorIntegral A.manifold (chartDim b) C K D T₀)
    (v : (line A).RealForms ⊤ ((n-1)*2))

open DivisorMetric.CompactSupport AnalyticGeometry.Intersection
variable [SigmaCompactSpace X] (hd : IsCompact (Weil.support D))
    (hc : intrinsicD D ∈ CurrentDR.Compact.distClosed (divisorBundle D).data 2)

include hd ht in
theorem geometric_value (hn : 0 < n)
    (t : Source.Test A.manifold (chartDim b) C K ((n-1)*2))
    (he : ∀ x ∈ Weil.support D,field A.manifold (chartDim b) C t.val x =
      field A.manifold (chartDim b) C (ambientForm b C v) x) :
    T₀ t = integrate D b hc (placed (divisorBundle D).data v) := by
  have hs : (intrinsicD D).val ∈ CurrentDR.Compact.dist (divisorBundle D).data 2 := hc
  obtain ⟨J,hj,hJ⟩ := hs
  have hT : Carries (intrinsicD D).val J := hJ
  obtain ⟨w,hw,ha⟩ := adapted_weights D b (hj.union hd)
  obtain ⟨g,hg,h⟩ := test_of_weights D b C K ht v hn w ha
  rw [integrate,pair_eq b _ _ hT hj w (subset_union_left.trans hw),hg]
  exact supported_eq D b C K ht _ _ fun y hy =>
    (he y hy).trans (h y (hw (Or.inr hy))).symm

include hd ht in
theorem geometric_cut (hn : 0 < n)
    (χ : Cutoff A.manifold (chartDim b) (Weil.support D)) :
    T₀ (Cut A.manifold (chartDim b) C K χ (ambientForm b C v)) =
      integrate D b hc (placed (divisorBundle D).data v) :=
  geometric_value D b C K ht v hd hc hn _ fun _ hx =>
    (cut_near _ _ _ _ _ _ hx).self_of_nhds

variable [MeasurableSpace X] [BorelSpace X] (G : Fundamental.Metric b)
    {g : (divisorBundle D).data.Metric}

include hd ht in
theorem formula_201_geometric (hn : 0 < n) (ha : CompactSupport.Adapted D g)
    (η : (line A).ClosedReal ⊤ ((n-1)*2))
    (χ : Cutoff A.manifold (chartDim b) (Weil.support D)) :
    T₀ (Cut A.manifold (chartDim b) C K χ (ambientForm b C η.val)) =
      Hodge.integral G (Pairing.wedge (ChernProduct.curvature g) ((line A).asBase η.val)) :=
  (geometric_cut D b C K ht _ hd ha.intrinsic_support hn χ).trans
    (integral_common G ha (Pairing.closed_real η))


end ANNS.ChapterIII.ComplexGeometry.CurveMass