module

public import ANNS.ChapterIII.CartanSerreScalars
public import ANNS.ChapterIII.ReductionAtlas
public import ANNS.ChapterIII.CanonicalThickening
public import ANNS.ChapterIII.SpaceCoherence
public import Oka.SerreSupport

/-! # III.2.174. Cartan–Serre finiteness with the actual right derived functor of ANNS -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Oka.Grauert (moduleSupport)
open ThickModel
variable {M : SheafOfModules.{0} (structureSheaf R)}

/-- The structure map of the original space reduces to the usual constant functions. -/
theorem compatible_scalars (h : IsComplexSpace R) :
    ((thickening h).map ⊤).comp R.scalar = (atlas h).scalars := by
  ext z
  apply (functions h).ext
  intro p
  exact (value_eq p (R.scalar z) h).trans
    ((LocalCoordinates.scalar_value R p.val z).trans ((atlas h).ev_scalars z p).symm)

/-- The cohomology group of II.3.61 with its specified, possibly nonreduced scalars. -/
abbrev cohomology (R : LocRingSpC) (M : SheafOfModules.{0} (structureSheaf R)) (q : ℕ) :=
  (sheafCohomology (TopCat.of R.space) (structureSheaf R) ⊤ q).obj M

/-- Compactness of the support is enough in every degree. -/
theorem finite_of_support (h : IsComplexSpace R) (m : Coherent M)
    (k : IsCompact (moduleSupport M)) (q : ℕ) :
    let _ := scalarModule M R.scalar q
    FiniteDimensional ℂ (cohomology R M q) := by
  let := h.hausdorff
  let := remark_2_30 h
  let := h.countable
  let _ := scalarModule M R.scalar q
  let _ := Oka.Grauert.Serre.complexModule R.scalar M q
  have := Oka.Grauert.cartan_serre_support_thickening (thickening h) (atlas h) R.scalar
    (compatible_scalars h) k ((coherent_iff_oka _).mp m) q
  exact Module.Finite.equiv (linearComparison M R.scalar q).symm

theorem finite (h : IsComplexSpace R) [CompactSpace R.space] (m : Coherent M) (q : ℕ) :
    let _ := scalarModule M R.scalar q
    FiniteDimensional ℂ (cohomology R M q) :=
  finite_of_support h m (Oka.Grauert.support_closed M).isCompact q

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre


