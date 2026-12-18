module

public import ANNS.ChapterIII.PointPrimeDivisor
public import ANNS.ChapterIII.ProjectiveTransitions
public import ANNS.ChapterIII.PulledEquations

/-! # ANNS III.2.66. Affine chart, base point [0:1] and its local parameter -/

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

namespace PointOnLine

open ANNS.Projective ProjectiveAtlas ProjectiveMetric ProjectiveMetric.Annuli
open LocalEquation Fractions Principal Along
open scoped LinearAlgebra.Projectivization nonZeroDivisors

set_option maxRecDepth 4096

abbrev modelAtlas := standard 1
abbrev base := modelAtlas.object
abbrev p : Space 1 := axis 1
abbrev chart (i : Fin 2) : Opens base.space := ⟨(patch i).source,(patch i).open_source⟩

theorem manifold : IsComplexManifold base := (standard_manifold 1).1

theorem affine_zero (i : Fin 2) : affinePoint i 0 = axis i := rfl
theorem hp : p ∈ chart 1 := affine_mem 1 0

theorem in_chart {x : Space 1} : x ∈ chart 0 ↔ x ≠ p := by
  change x ∈ (patch 0).source ↔ x ∉ ({axis 1} : Set (Space 1))
  rw [← omitted 0 1 (by decide),mem_compl_iff,not_not]

theorem cover : iSup chart = ⊤ :=
  top_unique fun x _ ↦ Opens.mem_iSup.mpr
    ((source_cover 1 0 (by decide) x).elim (fun hx ↦ ⟨1,hx⟩) (fun hx ↦ ⟨0,hx⟩))

theorem affine_regular (i : Fin 2) : Atlas.line.Regular modelAtlas (affinePoint i) := by
  intro z
  refine (Atlas.regularAt_iff (standard_chart i) (affine_mem i z)).mpr
    ⟨(affine_cont i).continuousAt,fun k ↦ ?_⟩
  apply Atlas.line_good.mpr
  have h : (fun t ↦ patch i (affinePoint i t) k) = id :=
    funext fun t ↦ congrFun (affine_chart _ _) k
  rw [show (fun t ↦ (affine (pivot i)).e (affinePoint i t) k) = id from h]
  exact analyticAt_id

abbrev param (i : Fin 2) := Atlas.morphism (affine_regular i)

def coordinate (i : Fin 2) : Sections base.space (chart i) :=
  modelAtlas.ofGood (chart i) (coord i)
    (fun _ hx ↦ Atlas.good_pi.mp (Atlas.good_chart (standard_chart i) hx) (0 : Fin 1))

theorem coordinate_value (i : Fin 2) (x : chart i) :
    base.value x (coordinate i) = coord i x.val := Atlas.value _ _

theorem coordinate_pull (i : Fin 2) :
    ClosedChart.pull (param i) (U := chart i) (affine_mem i) (coordinate i) =
      Cartier.Twist.Multiplicity.z := by
  apply Subtype.ext
  exact funext fun z ↦ coord_affine i z.val

end PointOnLine

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
