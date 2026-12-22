module

public import ANNS.ChapterIII.CompactDivisorChern
public import ANNS.ChapterIII.DivisorRepresentative

/-! # ANNS III.2.146. Formula (200) in supported cohomology, including signed divisors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport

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


open Atlas Cartier Cartier.Twist PairFrame
variable [T2Space X] [SecondCountableTopology X] (D : Weil.Divisor A.object)
    (g g' : (divisorBundle D).data.Metric)

open CurrentDR.Compact
variable {D g g'}

theorem Adapted.intrinsic_support (ha : Adapted D g) :
    intrinsicD D ∈ distClosed (divisorBundle D).data 2 := by
  rw [← sub_add_cancel (intrinsicD D) (smoothChern g),intrinsic_exact]
  exact AddSubgroup.add_mem _ (dist_d _ (primitive_support _ (logD_integrable D g) ha.log_compact))
    (incl (divisorBundle D).data 2 ha.cycle).property

def supportedD (D : Weil.Divisor A.object)
    (hc : intrinsicD D ∈ distClosed (divisorBundle D).data 2) :
    DistH (divisorBundle D).data 1 :=
  distClass (divisorBundle D).data 1 ⟨_,hc⟩

/-- (200). Both the current and the primitive witnessing equality have compact support. -/
theorem formula_200 (ha : Adapted D g) :
    toCurrents (divisorBundle D).data 1 ha.alpha = supportedD D ha.intrinsic_support :=
  ((d_equal (divisorBundle D).data (k := 1) ⟨_,ha.intrinsic_support⟩
     (incl (divisorBundle D).data 2 ha.cycle)).mpr
     ⟨⟨_,primitive_support (divisorBundle D).data (logD_integrable D g) ha.log_compact⟩,
       (intrinsic_exact D g).symm⟩).symm

/-- Lemma III.2.146 through (200). No desingularization is used to construct the
comparison or to compute the image in ordinary real cohomology. -/
theorem lemma_2_146 (D : Weil.Divisor A.object) (b : A.Pure n)
    (hd : IsCompact (Weil.support D)) :
    ∃ (g : (divisorBundle D).data.Metric) (ha : Adapted D g),
      toCurrents (divisorBundle D).data 1 ha.alpha = supportedD D ha.intrinsic_support ∧
      (∀ g' : (divisorBundle D).data.Metric,∀ hb : Adapted D g', ha.alpha = hb.alpha) ∧
      forget (divisorBundle D).data 1 ha.alpha = g.realClass ⊤ := by
  obtain ⟨g,ha⟩ := adapted_exists D b hd
  exact ⟨g,ha,formula_200 ha,fun _ hb => ha.independent hb,ha.forget_alpha⟩

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport