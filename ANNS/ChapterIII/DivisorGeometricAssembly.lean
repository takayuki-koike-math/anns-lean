module

public import ANNS.ChapterIII.DivisorGeometricPiece

/-! # ANNS III.2.139, (195), (201). Assembling the compactly supported test -/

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

include ht in
theorem test_of_weights (hn : 0 < n)
    (w : Pairing.Weights (divisorBundle D).data)
    (ha : ∀ i,∃ (x : X) (u : DivisorMetric.Adapted D),w.chart i = adaptedWindow D b x u) :
    ∃ t : Source.Test A.manifold (chartDim b) C K ((n-1)*2),
      2^n * w.applyTo (intrinsicD D).val (placed (divisorBundle D).data v) = T₀ t ∧
      ∀ y ∈ w.region,field A.manifold (chartDim b) C t.val y =
        field A.manifold (chartDim b) C (ambientForm b C v) y := by
  choose x u e using ha
  let t (i : w.I) := localPiece D b (x i) (u i) v (w.smooth i) C K
  refine ⟨∑ i,t i,?_,?_⟩
  · rw [Pairing.Weights.applyTo,Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e i]
    exact localPiece_value D b (x i) (u i) (w.smooth i) C K hn ht v
  intro y hy
  apply field_of_point b y C
  change pointLM A.manifold (chartDim b) C K _ y (∑ i,t i) = _
  rw [map_sum]
  have hs (i : w.I) : pointLM A.manifold (chartDim b) C K _ y (t i) =
      w.f i y • atPoint A.manifold (chartDim b) C (ambientForm b C v) y :=
    localPiece_at D b (x i) (u i) v (w.smooth i) (w.compact i)
      (by rw [← e i]; exact w.sub i) (w.off i) C K y
  apply ContinuousAlternatingMap.ext
  intro z
  rw [Finset.sum_congr rfl (fun i _ => hs i)]
  simp only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    ← Finset.sum_mul,w.sum hy,one_mul]

include ht in
theorem supported_eq (t t' : Source.Test A.manifold (chartDim b) C K ((n-1)*2))
    (he : ∀ y ∈ Weil.support D,field A.manifold (chartDim b) C t.val y =
      field A.manifold (chartDim b) C t'.val y) :
    T₀ t = T₀ t' := by
  rw [← sub_eq_zero,← map_sub]
  apply ht.support
  intro y hy
  let := A.manifold.hausdorff
  let := (chartDim b).charted
  let := (chartDim b).real ∞
  have h := he y hy
  unfold field at h ⊢
  change ANNS.ManifoldSimplexCurrents.scalarForm C (t.val - t'.val) y = 0
  simp only [ANNS.ManifoldSimplexCurrents.scalarForm,
    ← ANNS.SmoothBundle.CoordinateCover.globalEvaluation_apply,map_sub] at h ⊢
  exact sub_eq_zero.mpr h


end ANNS.ChapterIII.ComplexGeometry.CurveMass