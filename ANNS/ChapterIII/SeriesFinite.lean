module

public import ANNS.ChapterIII.SeriesCurrent

/-! # ANNS III.2.100. Compatibility with the finite families used on smooth sheets and on proper models. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}


namespace Family

variable (P : Family p n)

def series : Series p n :=
  ⟨P.ι,P.sheet,(hasSum_fintype _).summable⟩

theorem series_inside (h : P.Inside U) : P.series.Inside U := by
  let K i := (P.sheet i).F '' (P.sheet i).box
  have hc (i) : IsCompact (K i) :=
    (P.sheet i).compact.image_of_continuousOn (P.sheet i).point
  exact ⟨⋃ i,K i,isCompact_iUnion hc,iUnion_subset (fun i => (h i).image_subset),
    fun i z hz => mem_iUnion.mpr ⟨i,z,hz,rfl⟩⟩

theorem series_mass (h : P.L1 g) : P.series.L1 g :=
  ⟨h,(hasSum_fintype (fun i : P.ι => (P.sheet i).volumeTerm _)).summable⟩

theorem series_admissible (h : P.Admissible u) : P.series.Admissible u :=
  ⟨h,(hasSum_fintype (fun i : P.ι => (P.sheet i).volumeTerm _)).summable⟩

theorem series_functional (Ω : Opens (H n)) (h : P.L1 g) :
    P.series.functional Ω (P.series_mass h) = P.functional Ω h := by
  apply LinearMap.ext
  intro η
  rw [Series.functional_apply,functional_apply]
  exact (hasSum_fintype (fun i : P.ι => (P.sheet i).integral (h i) η)).tsum_eq

theorem series_weighted (Ω : Opens (H n)) (h : P.L1 g) :
    P.series.weighted Ω (P.series_mass h) = P.weighted Ω h := by
  apply action_ext
  intro φ w
  rw [Series.weighted_action,weighted_action,series_functional]

end Family

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
