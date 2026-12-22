module

public import ANNS.ChapterIII.CompactDivisorComparison
public import ANNS.ChapterIII.CurrentClosedPair
public import ANNS.ChapterIII.CurrentSmoothIntegral

/-! # ANNS III.2.146. Formula (201) for the intrinsic integration current -/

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

open CurrentDR
variable [SigmaCompactSpace X] (b : A.Pure n)

/-- Integrate by pairing with the intrinsic current of III.2.139. The support
witness does not affect the value, and the form need not have compact support. -/
def integrate (hc : intrinsicD D ∈ Compact.distClosed (divisorBundle D).data 2)
    (η : (divisorBundle D).data.BaseForm ⊤) : ℂ :=
  Pairing.pair b (intrinsicD D).val hc η

variable {D g} [MeasurableSpace X] [BorelSpace X] {b : A.Pure n} (G : Fundamental.Metric b)

theorem formula_201_base (ha : Adapted D g) {η : (divisorBundle D).data.BaseForm ⊤}
    (hη : Pairing.ClosedTest η) :
    integrate D b ha.intrinsic_support η =
      Hodge.integral G (Pairing.wedge ((divisorBundle D).data.asBase (g.chernReal ⊤)) η) := by
  let P := (divisorBundle D).data
  have he : Compact.distClass P 1 ⟨intrinsicD D,ha.intrinsic_support⟩ =
      Compact.distClass P 1 (Compact.incl P 2 ha.cycle) := (formula_200 ha).symm
  exact (Pairing.pair_congr b _ _ he hη).trans
    (Pairing.pair_integral G (g.chernReal ⊤) ha.curvature_support η)

/-- Equation (201), with the closed form of degree 2n−2 in the real de Rham complex. -/
theorem formula_201 (ha : Adapted D g)
    (η : (divisorBundle D).data.ClosedReal ⊤ ((n-1)*2)) :
    integrate D b ha.intrinsic_support ((divisorBundle D).data.asBase η.val) =
      Hodge.integral G (Pairing.wedge ((divisorBundle D).data.asBase (g.chernReal ⊤))
        ((divisorBundle D).data.asBase η.val)) :=
  formula_201_base G ha (Pairing.closed_real η)

theorem lemma_2_146_integral (D : Weil.Divisor A.object) (hd : IsCompact (Weil.support D)) :
    ∃ (g : (divisorBundle D).data.Metric) (ha : Adapted D g),
      Compact.toCurrents (divisorBundle D).data 1 ha.alpha = supportedD D ha.intrinsic_support ∧
      ∀ η : (divisorBundle D).data.ClosedReal ⊤ ((n-1)*2),
        integrate D b ha.intrinsic_support ((divisorBundle D).data.asBase η.val) =
          Hodge.integral G (Pairing.wedge ((divisorBundle D).data.asBase (g.chernReal ⊤))
            ((divisorBundle D).data.asBase η.val)) := by
  obtain ⟨g,ha⟩ := adapted_exists D b hd
  exact ⟨g,ha,formula_200 ha,formula_201 G ha⟩

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport