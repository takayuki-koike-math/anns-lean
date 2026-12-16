module

public import ANNS.ChapterII.FaceNeighborhoodCohomology
public import ANNS.ChapterII.FaceNeighborhoodMetric
public import ANNS.ChapterII.FaceNeighborhoodLocal

/-! # ANNS II.3.117. Canonical restriction maps, including inverse formulas with arbitrary additive coefficients. -/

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

include T in
theorem metric : MetrizableSpace X := by
  have := metrizable T.complex
  exact T.homeomorph.isEmbedding.metrizableSpace

def cechRestriction : Global (GX (TopCat.of N) G) q ≃+ Global (GX (TopCat.of Z) G) q := by
  have := metric T
  let : MetricSpace X := metrizableSpaceMetric X
  have := open_lc T N
  exact r.cech G q StronglyLocallyContractibleSpace.locallyContractible

def sheafRestriction : Hs (GX (TopCat.of N) G) q ≃+ Hs (GX (TopCat.of Z) G) q := by
  have := metric T
  let : MetricSpace X := metrizableSpaceMetric X
  have := open_lc T N
  exact r.sheaf G q StronglyLocallyContractibleSpace.locallyContractible

theorem sheafRestriction_apply (x : Hs (GX (TopCat.of N) G) q) :
    sheafRestriction T r G q x = pullConstant r.i G q x := rfl

theorem sheafRestriction_symm (x : Hs (GX (TopCat.of Z) G) q) :
    (sheafRestriction T r G q).symm x = pullConstant r.p G q x := rfl

theorem cechRestriction_apply (x : Global (GX (TopCat.of N) G) q) :
    cechRestriction T r G q x = globalPull r.i G q x := rfl

theorem cechRestriction_symm (x : Global (GX (TopCat.of Z) G) q) :
    (cechRestriction T r G q).symm x = globalPull r.p G q x := rfl

theorem restriction_global (x : Global (GX (TopCat.of N) G) q) :
    sheafRestriction T r G q (globalMap _ q x) =
      globalMap _ q (cechRestriction T r G q x) :=
  pullConstant_global r.i x

end ANNS.ChapterII.FaceNeighborhood
