module

public import ANNS.ChapterIII.ReductionAtlas
public import ANNS.ChapterIII.CanonicalThickening
public import ANNS.ChapterIII.IdealModuleSupport
public import ANNS.ChapterIII.NonreducedSingular

/-! # ANNS III.2.52. The analytic support of the nilradical via the canonical thickening -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace SingularLocus

open Reduction DefiningIdeal Components

theorem coherent_support (h : IsComplexSpace R) {M : SheafOfModules.{0} (structureSheaf R)}
    (hm : Coherent M) : AnalyticSubset R (Oka.Grauert.moduleSupport M) :=
  (ThickModel.analytic_iff h).mpr
    (Oka.Grauert.support_analytic_thickening (ThickModel.thickening h) (ThickModel.atlas h)
      ((coherent_iff_oka M).mp hm))

theorem analytic_nilSupport (h : IsComplexSpace R) : AnalyticSubset R (nilSupport R) := by
  have hn := nil_coherent h
  unfold nilSupport
  rw [← ThickModel.support_eq (nil R) hn.1]
  exact coherent_support h hn

theorem of_reduction (h : IsComplexSpace R)
    (hr : AnalyticSubset (object R) (singular (object R))) :
    AnalyticSubset R (singular R) := by
  rw [decomposition h]
  refine Branches.analytic_union ((Reduction.analytic_iff h).mp ?_) (analytic_nilSupport h)
  have e : topology R ⁻¹' ((topology R).symm ⁻¹' singular (object R)) = singular (object R) := by
    ext p
    rw [Set.mem_preimage,Set.mem_preimage,Homeomorph.symm_apply_apply]
  rwa [e]

end SingularLocus

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
