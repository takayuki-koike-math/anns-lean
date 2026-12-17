module

public import ANNS.ChapterIII.IntegralPeriod
public import ANNS.ChapterIII.ChernNaturality
public import ANNS.ChapterII.FaceNeighborhoodCohomology

/-! # ANNS III.2.25. The integral formula for every holomorphic line bundle on the projective line -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace LineDegree

open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas ExponentialSequence
attribute [local instance] OrderedCech.has_ext

variable {ι κ τ : Type}

open ProjectiveMetric ProjectiveMetric.Annuli AnnularExponential ANNS.LineClass

open ProjectiveAtlas HolBundle
open scoped LinearAlgebra.Projectivization
set_option maxRecDepth 4096

open Presentation

theorem transfer {A : Atlas X} [T2Space X] [ParacompactSpace X]
    (L Q : Object A 1) (h : L.data.Metric) :
    pullDR (F := 𝟙 X) L.data Q.data (Atlas.identity A) ⊤ 2 (h.realClass ⊤) =
      (Q.data.deRhamTwo (X := X)).symm (L.data.realC1 (X := X)) := by
  apply (Q.data.deRhamTwo (X := X)).injective
  rw [AddEquiv.apply_symm_apply]
  have e := deRhamTwo_natural (F := 𝟙 X) L.data Q.data (Atlas.identity A) (h.realClass ⊤)
  rw [FaceNeighborhood.StrongRetraction.pull_id] at e
  exact e.trans (Presentation.Metric.proposition_2_22 (X := X) h)

theorem id_regular : (standard 1).Regular (standard 1) (𝟙 Line) := Atlas.identity _

/-- Use the identity map to read a scalar form carried by an arbitrary presentation
in the two tangent charts, without a choice of trivialization of L. -/
def integralCurvature {L : BundleOnLine} (h : L.data.Metric) : ℝ :=
  integrate 2 (pullReal (F := 𝟙 Line) L.data tangent.data id_regular ⊤ 2 (h.chernReal ⊤))

theorem integralCurvature_period {L : BundleOnLine} (h : L.data.Metric) :
    integralCurvature h = period (integralC1 L) := by
  change integralDR (pullDR (F := 𝟙 Line) L.data tangent.data id_regular ⊤ 2 (h.realClass ⊤)) =
    integralDR ((Presentation.deRhamTwo (X := Line) tangent.data).symm
      (Presentation.realC1 (X := Line) L.data))
  exact congrArg integralDR (transfer (X := Line) L tangent h)

theorem integralCurvature_degree {L : BundleOnLine} (h : L.data.Metric) :
    integralCurvature h = (degree (integralC1 L) : ℝ) :=
  (integralCurvature_period h).trans (period_degree _)

theorem integralCurvature_hyperplane (h : hyperplane.data.Metric) :
    integralCurvature (L := hyperplane) h = 1 :=
  (integralCurvature_period h).trans period_dual

theorem integralCurvature_taut (h : taut.data.Metric) :
    integralCurvature (L := taut) h = -1 :=
  (integralCurvature_period h).trans period_taut


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
