module

public import ANNS.ChapterIII.FermatCharts
public import ANNS.ChapterIII.ComplexModels
public import ANNS.ChapterIII.RegularLocus
public import ANNS.ChapterIII.HolomorphicDimension
public import ANNS.ChapterIII.TransportModeledAt

/-! # ANNS III.2.53. An empty singular locus for the projective cubic with its analytic structure -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

open ANNS.Projective Atlas ProjectiveAtlas
open scoped LinearAlgebra.Projectivization

namespace Fermat

open AnalyticGeometry

abbrev ideal := P.vanishing curve
abbrev space := ideal.object

theorem support : ideal.support = curve := Atlas.vanishing_support submanifold.analytic

theorem manifold (q : ideal.base) : ModeledAt space q 1 := by
  let p : curve := ⟨q.val,support.le q.property⟩
  have hm : ModeledAt submanifold.atlas.object p (submanifold.atlas.dim p) :=
    submanifold.atlas.modeledAt p
  rw [dimension p] at hm
  exact hm.ofIsoAt submanifold.closedIso (Subtype.ext (submanifold.closedIso_base p))

theorem singular_empty : Reduction.singular space = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦ hq ⟨1,manifold q⟩

theorem example_2_53 : IsSubmanifold P curve ∧ P.AnalyticSubset curve ∧
    (∀ q : ideal.base, ModeledAt space q 1) ∧ Reduction.singular space = ∅ :=
  ⟨submanifold,submanifold.analytic,manifold,singular_empty⟩

end Fermat

end ANNS.ChapterIII.ComplexGeometry
