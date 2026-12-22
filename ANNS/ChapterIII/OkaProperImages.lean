module

public import ANNS.ChapterIII.AnalyticNilSupport
public import ANNS.ChapterIII.ProperDirectImage
public import Oka.GrauertLocalRemmert

/-! # Remmert after III.2.171. Properness on just the analytic subset suffices -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}

/-- Remmert for an analytic subset. The entire map need not be proper. -/
theorem analytic_proper_image (f : R ⟶ T) (h : IsComplexSpace R) (k : IsComplexSpace T)
    {E : Set R.space} (e : AnalyticSubset R E)
    (p : IsProperMap (fun x : E ↦ f.val.base x.val)) :
    AnalyticSubset T (f.val.base '' E) := by
  apply (ThickModel.analytic_iff k).mpr
  exact @Oka.Grauert.remmert_hausdorff R.space T.space _ _ _ _ _ E h.hausdorff k.hausdorff
    (ThickModel.reducedMap h k f) (ThickModel.atlas h)
    (ThickModel.atlas k) ((ThickModel.analytic_iff h).mp e) p

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

