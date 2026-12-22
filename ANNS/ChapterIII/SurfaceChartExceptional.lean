module

public import ANNS.ChapterIII.SurfaceChartPanel

/-! # ANNS III.2.71–72. Centred stalk maps over the entire exceptional fibre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification LocalCoordinates
open Cartier Cartier.Pullback LocalEquation Fractions
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
open IsLocalRing ANNS.ChapterIII.ComplexTangent PointBlowup
open scoped ENat LinearAlgebra.Projectivization
open PointPrincipal
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {M : Atlas X} {N : Atlas Y} {p : X} {q : Y} {n m k : ℕ}
variable [T1Space X] (c : Center M p 1) {z : c.space}

theorem centred (i : Fin 2) (hz : z ∈ c.divisor) (hi : z ∈ (panel c i).source) :
    ∀ᶠ w in 𝓝 z, c.e (c.proj w) i = (upstairs c i hi).e w 1 ∧
      c.e (c.proj w) (i.succAbove 0) = (upstairs c i hi).e w 1 *
        ((upstairs c i hi).e w 0 + panel c i z 0) := by
  have he : panel c i z 1 = 0 := by
    rw [← (formula c i hi).1,show c.proj z = p from hz,c.zero]
    rfl
  filter_upwards [(panel c i).open_source.eventually_mem hi] with w hw
  change c.e (c.proj w) i = panel c i w 1 - panel c i z 1 ∧
    c.e (c.proj w) (i.succAbove 0) = (panel c i w 1 - panel c i z 1) *
      (panel c i w 0 - panel c i z 0 + panel c i z 0)
  rw [he,sub_zero,sub_add_cancel]
  exact formula c i hw

theorem has_chart (hz : z ∈ c.divisor) : HasChart (sharp c.morphism z) := by
  obtain ⟨i,hi⟩ := cover c hz
  exact of_formula c.morphism (upstairs c i hi) (downstairs c hz) i
    (panel c i z 0) (centred c i hz hi)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
