module

public import ANNS.ChapterIII.DistributionClass
public import ANNS.ChapterIII.DistributionPotential
public import ANNS.ChapterIII.ChernRepresentative

/-! # ANNS III.2.139–140. Normalization of the real Chern cocycle under the smooth-to-current map -/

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

open CurrentDR LocalDolbeault Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic.PotentialCurrent
open scoped TensorProduct

theorem weight_scalar :
    smoothDistr a.domain (h.φ a) = potential a.domain (h.weight a ∘ a.e.symm) := by
  have hi : L1 a.domain (h.weight a ∘ a.e.symm) :=
    (h.smooth_weight a).continuousOn.locallyIntegrableOn a.domain.isOpen.measurableSet
  apply ContinuousLinearMap.ext
  intro φ
  rw [potential,smoothDistr_integral,regular_integral hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem a.domain.isOpen.measurableSet] with z hz
  rw [h.phi_apply a ⟨z,hz⟩]
  rfl

theorem weight_current :
    asCurrent a.domain (h.localWeight a) =
      potential a.domain (h.weight a ∘ a.e.symm) ⊗ₜ[ℂ] 1 := by
  rw [Metric.localWeight,scalar_eq,asCurrent,TensorProduct.map_tmul,
    LinearMap.id_apply,weight_scalar]

theorem asCurrent_dc (v : Local Ω) :
    dc (currentDirection Ω) (asCurrent Ω v) = asCurrent Ω (dc (direction Ω) v) :=
  (intertwine_dc (asCurrent Ω) (R:=direction Ω) (S:=currentDirection Ω)
    (fun s w => (asCurrent_derivative s w).symm) v).symm

def smoothChern : Closed L.data 2 := includeClosed L.data 2 (h.chernCocycle ⊤)

theorem smoothChern_read :
    (smoothChern h).val.val a = curvature h a := by
  change asCurrent a.domain ((Complex.I / (2 * (Real.pi:ℂ))) • h.lineTheta a) = _
  rw [h.formula_149,← LocalDolbeault.Potentials.asCurrent_d,← asCurrent_dc,weight_current]
  change dd a.domain (h.weight a ∘ a.e.symm) = _
  rw [dd_eq,curvature,SingularMetric.curvature,SingularMetric.smooth_weight]

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

theorem class_smooth [T2Space X] [ParacompactSpace X] :
    ofClosed L.data 2 (smoothChern h) =
      comparison L.data 1 ((deRhamTwo (X:=TopCat.of X) L.data).symm
        (realC1 (X:=TopCat.of X) L.data)) := by
  rw [Metric.realC1_representative (X:=TopCat.of X) h]
  exact (compare_class L.data (k:=1) (h.chernCocycle ⊤)).symm


end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
