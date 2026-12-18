module

public import ANNS.ChapterIII.ReductionMap

/-! # ANNS III.2.38. The reduction in every quotient chart is cut out by the radical ideal -/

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

namespace Reduction

open DefiningIdeal

variable (J : DefiningIdeal R)

theorem nil_image (p : J.base) :
    Ideal.map (J.germRestrict p) ((radical J).atPoint p.val) =
      (nil J.object).atPoint p := by
  rw [radical_stalk,atPoint,Ideal.map_radical_of_surjective (J.germRestrict_surjective p)
    (J.germRestrict_ker p).le]
  have h : Ideal.map (J.germRestrict p) (J.atPoint p.val) = ⊥ :=
    eq_bot_iff.mpr (Ideal.map_le_iff_le_comap.mpr (J.germRestrict_ker p).ge)
  rw [h]

theorem matching : ClosedChart.Matches (radical J) (nil J.object) J.inclusionMap := by
  intro S f
  rw [vanishes_stalk,vanishes_stalk]
  refine forall_congr' fun p ↦ ?_
  rw [← nil_image,Ideal.map_le_iff_le_comap]
  refine iff_of_eq (congrArg ((radical J).atPoint (f.val.base p).val ≤ ·) ?_)
  apply Ideal.ext
  intro z
  rw [Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker]
  change _ ↔ (f ≫ J.inclusionMap).val.stalkMap p z = 0
  rw [LocRingSpC.comp_stalk]
  rfl

theorem vanish : J.Vanishes (radical J).inclusionMap := by
  rw [vanishes_stalk]
  intro p
  change J.atPoint p.val ≤ RingHom.ker ((radical J).germRestrict p)
  rw [DefiningIdeal.germRestrict_ker,radical_stalk]
  exact Ideal.le_radical

def chart : object J.object ≅ (radical J).object :=
  IteratedQuotient.iso J (nil J.object) (radical J) (matching J) (vanish J)

theorem chart_comp :
    (chart J).hom ≫ (radical J).inclusionMap = inclusion J.object ≫ J.inclusionMap :=
  IteratedQuotient.iso_comp J (nil J.object) (radical J) (matching J) (vanish J)

theorem radical_coherent (h : IsComplexSpace R) (hj : LocallyFinitelyGenerated J.asModule) :
    (radical J).IsCoherent := by
  rw [← nullstellensatz h J hj]
  exact theorem_2_163 h (AnalyticGeometry.analytic_support J hj)

theorem radical_support : (radical J).support = J.support := by
  ext p
  rw [mem_support,mem_support,radical_stalk,ne_eq,Ideal.radical_eq_top]

end Reduction

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
