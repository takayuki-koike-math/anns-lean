module

public import ANNS.ChapterIII.SurfaceChartFormula

/-! # ANNS III.2.71–72. Both affine charts of the geometric blowup -/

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

/-- Coordinate 0 is the affine slope, coordinate 1 is the exceptional equation. -/
def panel (i : Fin 2) : OpenPartialHomeomorph c.space (H 2) :=
  c.inner.trans (Tautological.coord (basis 1) (ProjectiveAtlas.frame (basis 1) i))

theorem admitted (i : Fin 2) : c.atlas.Admits ⟨2,panel c i⟩ :=
  Atlas.pull_chart c.inner (fun _ => c.inner_hol) (fun _ => c.inner_inv)
    (Tautological.admitted (basis 1) _)

theorem cover (hz : z ∈ c.divisor) : ∃ i : Fin 2, z ∈ (panel c i).source := by
  obtain ⟨i,hi⟩ := ProjectiveAtlas.cover (basis 1) (Tautological.line (basis 1) (c.inner z))
  exact ⟨i,c.inner_at ⟨z,hz⟩,hi⟩

theorem formula (i : Fin 2) (hz : z ∈ (panel c i).source) :
    c.e (c.proj z) i = panel c i z 1 ∧
    c.e (c.proj z) (i.succAbove 0) = panel c i z 1 * panel c i z 0 := by
  let e := ProjectiveAtlas.frame (basis 1) i
  let w := panel c i z
  have he : Tautological.param (basis 1) e (Slice.first 1 1 w) (Slice.last 1 1 w 0) =
      c.inner z := (Tautological.coord (basis 1) e).left_inv hz.2
  have hf := Tautological.formula_144 (basis 1) i (Slice.first 1 1 w) (Slice.last 1 1 w 0)
  rw [← c.chart_proj,← he]
  exact ⟨hf.1,hf.2 0⟩

def upstairs (i : Fin 2) (hz : z ∈ (panel c i).source) : Center c.atlas z 1 where
  e := (panel c i).trans (Atlas.translate (panel c i z))
  admitted := Atlas.admits_shift (admitted c i) _
  mem := ⟨hz,mem_univ _⟩
  zero := sub_self _

def downstairs (hz : z ∈ c.divisor) : Center M (c.proj z) 1 where
  e := c.e
  admitted := c.admitted
  mem := c.in_inner.mp (c.inner_at ⟨z,hz⟩)
  zero := by rw [show c.proj z = p from hz,c.zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
