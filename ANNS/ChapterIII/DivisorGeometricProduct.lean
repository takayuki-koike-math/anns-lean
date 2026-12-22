module

public import ANNS.ChapterIII.DivisorGeometricIntegral
public import ANNS.ChapterIII.CurveRealProduct

/-! # ANNS III.2, (204). The geometric current in (204) -/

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

open AnalyticGeometry.Intersection
variable [SigmaCompactSpace X] (hd : IsCompact (Weil.support D))
    (f : Fin (n-1) → Factor A)

include ht in
theorem formula_204_geometric (hn : 0 < n)
    (χ : Cutoff A.manifold (chartDim b) (Weil.support D)) :
    T₀ (Cut A.manifold (chartDim b) C K χ
      (ambientForm b C (productCycle (List.ofFn f) List.length_ofFn).val)) =
      divisorNumber D b hd f := by
  let h := (DivisorMetric.CompactSupport.adapted_exists D b hd).choose_spec
  exact geometric_cut D b C K ht _ hd h.intrinsic_support hn χ

include ht hd in
theorem divisor_geometric_perm (hn : 0 < n) (σ : Equiv.Perm (Fin (n-1)))
    (χ χ' : Cutoff A.manifold (chartDim b) (Weil.support D)) :
    T₀ (Cut A.manifold (chartDim b) C K χ
      (ambientForm b C (productCycle (List.ofFn (f ∘ σ)) List.length_ofFn).val)) =
    T₀ (Cut A.manifold (chartDim b) C K χ'
      (ambientForm b C (productCycle (List.ofFn f) List.length_ofFn).val)) := by
  rw [formula_204_geometric D b C K ht hd _ hn,
    formula_204_geometric D b C K ht hd _ hn,divisorNumber_perm]


end ANNS.ChapterIII.ComplexGeometry.CurveMass