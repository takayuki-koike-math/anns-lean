module

public import ANNS.ChapterIII.DivisorUniqueMetric

/-! # ANNS III.2.139–140. Equation (195) and the real first Chern class including all signed multiplicities -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open AnalyticGeometry AnalyticGeometry.Integration.Lelong
open Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation
open MeasureTheory
open scoped ContDiff Manifold ComplexOrder ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℂ}

open HolBundle HolBundle.Presentation
open KodairaEmbedding (Global ev evalFrame eval_good eval_zero_iff)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {L : HolBundle.Object A 1}
    (s : Global L) (h : L.data.Metric) (a b : L.data.Display) {x : X}


open Cartier Cartier.Twist PairFrame
variable [T2Space X] [SecondCountableTopology X] (D : Weil.Divisor A.object)

open AnalyticGeometry.Integration AnalyticGeometry.Integration.DivisorCurrent
open AnalyticGeometry.Integration.Lelong.LocalFormula
open AnalyticGeometry.Integration.Source (Centers Test)
variable (g : (divisorBundle D).data.Metric) (r : A.Pure n) (q : X)
    (C : Centers A.manifold (chartDim r)) (K : CompactExhaustion X)
    {T₀ : StrongDual ℂ (Test A.manifold (chartDim r) C K ((n-1)*2))}

abbrev Adapted := PairFrame (part A.manifold D) (part A.manifold (-D))

def adaptedWindow (u : Adapted D) : (divisorBundle D).data.Display :=
  window (ofWeil A.manifold D) r q (u.toEquation (parts A.manifold D))

theorem covers : ∃ u : Adapted D, q ∈ (adaptedWindow D r q u).base :=
  ⟨PairFrame.atPoint _ _ q,(chartDim r).mem q,at_mem _ _ _⟩

theorem formula_195 (ht : IsDivisorIntegral A.manifold (chartDim r) C K D T₀) (u : Adapted D) :
    let d := adaptedWindow D r q u
    ReadsCurrent A.manifold (chartDim r) C K T₀ q
      (curvature g d + dd d.domain (logD D g ∘ d.e.symm)) := by
  obtain ⟨_,_,hp,hn,rfl⟩ := split_current ht
  exact formula_195_parts (part_eff A.manifold D) (part_eff A.manifold (-D))
    (parts A.manifold D) g u r q C K hp hn

theorem reads_intrinsic (ht : IsDivisorIntegral A.manifold (chartDim r) C K D T₀)
    (u : Adapted D) :
    ReadsCurrent A.manifold (chartDim r) C K T₀ q
      ((intrinsicD D).val.val (adaptedWindow D r q u)) := by
  unfold intrinsicD
  rw [currentD_read]
  exact formula_195 D _ r q C K ht u

theorem intrinsic_exact :
    intrinsicD D - smoothChern g = CurrentDR.boundary (divisorBundle D).data 1
      (CurrentDR.primitive (logD_integrable D g)) := by
  rw [intrinsicD_eq D g,currentD_exact]

theorem intrinsic_class :
    CurrentDR.ofClosed (divisorBundle D).data 2 (intrinsicD D) = imageD D :=
  classD D _

theorem lemma_2_139 (ht : IsDivisorIntegral A.manifold (chartDim r) C K D T₀) :
    CurrentDR.Integrable (divisorBundle D).data (logD D g) ∧
    (∀ y : X,∃ u : Adapted D, y ∈ (adaptedWindow D r y u).base ∧
      ReadsCurrent A.manifold (chartDim r) C K T₀ y
        ((intrinsicD D).val.val (adaptedWindow D r y u))) ∧
    intrinsicD D - smoothChern g = CurrentDR.boundary (divisorBundle D).data 1
      (CurrentDR.primitive (logD_integrable D g)) ∧
    CurrentDR.ofClosed (divisorBundle D).data 2 (intrinsicD D) = imageD D := by
  refine ⟨logD_integrable D g,fun y => ?_,intrinsic_exact D g,intrinsic_class D⟩
  obtain ⟨u,hu⟩ := covers D r y
  exact ⟨u,hu,reads_intrinsic D r y C K ht u⟩


end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
