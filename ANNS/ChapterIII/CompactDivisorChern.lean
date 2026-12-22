module

public import ANNS.ChapterIII.CompactDivisorFlat
public import ANNS.ChapterIII.DistributionSupportClass
public import ANNS.ChapterIII.DistributionSupportedPotential
public import ANNS.ChapterIII.DivisorUniqueMetric
public import ANNS.ChapterIII.ChernRepresentative

/-! # ANNS III.2.146. The compact real Chern class, its independence and its image -/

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

open Bidegree CurrentDR.Compact
open scoped Classical

variable {D g g'}

theorem Adapted.curvature_support (ha : Adapted D g) :
    g.chernCocycle ⊤ ∈ smoothClosed (divisorBundle D).data 2 := by
  obtain ⟨K,hk,hD,he⟩ := ha.unit
  refine ⟨K,hk,fun d hd => ?_⟩
  change Bidegree.WithFrame.Connection.chernScale • g.lineTheta d = 0
  have hh := Set.disjoint_left.mp hd
  rw [flat_off D g d (fun y hy => ⟨fun h => hh hy (hD h),he y (hh hy)⟩),smul_zero]

def Adapted.cycle (ha : Adapted D g) : smoothClosed (divisorBundle D).data 2 :=
  ⟨_,ha.curvature_support⟩

/-- The real class is defined before applying the map to currents. -/
def Adapted.alpha (ha : Adapted D g) : SmoothH (divisorBundle D).data 1 :=
  smoothClass (divisorBundle D).data 1 ha.cycle

theorem Adapted.independent (ha : Adapted D g) (hb : Adapted D g') : ha.alpha = hb.alpha :=
  (s_equal (divisorBundle D).data (k := 1) ha.cycle hb.cycle).mpr
    ⟨⟨_,primitive_smooth g' g (hb.ratio_compact ha)⟩,Subtype.ext (g'.exact_difference g ⊤)⟩

theorem Adapted.forget_alpha (ha : Adapted D g) :
    forget (divisorBundle D).data 1 ha.alpha = g.realClass ⊤ := rfl

section
attribute [local instance] OrderedCech.has_ext

theorem Adapted.to_realC1 [ParacompactSpace X] (ha : Adapted D g) :
    deRhamTwo (X:=TopCat.of X) (divisorBundle D).data (forget (divisorBundle D).data 1 ha.alpha) =
      realC1 (X:=TopCat.of X) (divisorBundle D).data :=
  Metric.proposition_2_22 (X:=TopCat.of X) g
end

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport