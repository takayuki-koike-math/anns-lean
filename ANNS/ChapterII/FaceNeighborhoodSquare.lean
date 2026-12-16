module

public import ANNS.ChapterII.FaceNeighborhoodComparison

/-! # ANNS II.3.117. Singular, Čech and derived comparison commute with restriction and extension. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open ANNS.SimplicialStars ANNS.AlgebraicTopology Topology
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open SingularEdge BaseMap
attribute [local instance] has_ext enough
universe u v
variable {X : Type u} [TopologicalSpace X] {ι : Type v} {Z : Set X} (T : Triangulation X ι)
    {N : Opens X} (r : StrongRetraction Z N) (G : Type u) [AddCommGroup G] (q : ℕ)

variable {K : PreAbstractSimplicialComplex ι}

def comparisonRealization (e : X ≃ₜ realization K) :
    Hs (GX (TopCat.of X) G) q ≃+ SingularCohomology X G q := by
  have := metrizable K
  have := e.isEmbedding.metrizableSpace
  let : MetricSpace X := metrizableSpaceMetric X
  have := local_contractions K
  have := e.isOpenEmbedding.stronglyLocallyContractibleSpace
  exact SingularEdge.sheaf (X := TopCat.of X)
    StronglyLocallyContractibleSpace.locallyContractible G q

def onOpens (N : Opens X) :
    Hs (GX (TopCat.of N) G) q ≃+ SingularCohomology N G q := by
  have := metric T
  let : MetricSpace X := metrizableSpaceMetric X
  have := open_lc T N
  exact SingularEdge.sheaf (X := TopCat.of N)
    StronglyLocallyContractibleSpace.locallyContractible G q

variable (hz : IsSubcomplex T Z)

def onSubcomplex :
    Hs (GX (TopCat.of Z) G) q ≃+ SingularCohomology Z G q := by
  have := metric T
  let : MetricSpace X := metrizableSpaceMetric X
  have := subcomplex_lc T hz
  exact SingularEdge.sheaf (X := TopCat.of Z)
    StronglyLocallyContractibleSpace.locallyContractible G q

theorem restriction_singular (x : Hs (GX (TopCat.of N) G) q) :
    onSubcomplex T G q hz (sheafRestriction T r G q x) =
      r.singular G q (onOpens T G q N x) := by
  have := metric T
  let : MetricSpace X := metrizableSpaceMetric X
  exact sheafMap_pull r.i x

theorem extension_singular (x : Hs (GX (TopCat.of Z) G) q) :
    onOpens T G q N ((sheafRestriction T r G q).symm x) =
      (r.singular G q).symm (onSubcomplex T G q hz x) := by
  have := metric T
  let : MetricSpace X := metrizableSpaceMetric X
  exact sheafMap_pull r.p x

end ANNS.ChapterII.FaceNeighborhood
