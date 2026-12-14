module

import ANNS.ChapterI.BoundaryCurrentClosed

/-! A genuine boundary region: the closed coordinate half-space, with its
outward boundary sign. The atlas and the region data are constructed here. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function MeasureTheory TopologicalSpace
open scoped Manifold ContDiff
open ANNS ANNS.BoxFormStokes ANNS.ManifoldExteriorDerivative

namespace BoundaryRegionsExample

def charts (n : ℕ) : Unit → OpenPartialHomeomorph (Model n) (Model n) :=
  fun _ ↦ chartAt (Model n) 0

theorem oriented (n : ℕ) : OrientedAtlasIntegral.OrientedCover (charts n) where
  smooth _ := IsManifold.chart_mem_maximalAtlas 0
  covers x := ⟨(),mem_univ x⟩
  positive := by
    intro i j y _
    change 0 < (fderiv ℝ (id : Model n → Model n) y).det
    rw [fderiv_id]
    change (0 : ℝ) < (LinearMap.id : Model n →ₗ[ℝ] Model n).det
    simp

def halfspace {n : ℕ} (i : Fin (n+1)) : BoundaryDomainCharts (charts n) (halfSpace i) where
  kind _ := .boundary i
  mem_iff _ _ _ := Iff.rfl

-- The canonical global boundary integral is an actual outward face integral.
example {n : ℕ} (i : Fin (n+1)) (K : Compacts (Model n))
    (η : Section (E := Model n) (M := Model n) n)
    (hη : ContDiffOn ℝ ∞ (coordinate (charts n ()) η) univ)
    (hK : ∀ x ∉ K,η x=0) :
    (halfspace i).boundaryIntegral (oriented n) K η=
      -(∫ y : Fin n → ℝ,faceCoefficient n i (coordinate (charts n ()) η (i.insertNth 0 y))) := by
  have hs (j : Unit) : ContDiffOn ℝ ∞ (coordinate (charts n j) η) (charts n j).target := hη
  rw [(halfspace i).boundaryIntegral_eq_chart (oriented n) K η hs hK () (subset_univ _)]
  change -(∫ y in (univ : Set (Fin n → ℝ)),_)=_
  simp only [Measure.restrict_univ]

-- The same boundary expression is independent of the compact support bound.
example {n : ℕ} (i : Fin (n+1)) (K L : Compacts (Model n))
    (η : Section (E := Model n) (M := Model n) n)
    (hη : ContDiffOn ℝ ∞ (coordinate (charts n ()) η) univ)
    (hK : ∀ x ∉ K,η x=0) (hL : ∀ x ∉ L,η x=0) :
    (halfspace i).boundaryIntegral (oriented n) K η=(halfspace i).boundaryIntegral (oriented n) L η :=
  (halfspace i).boundaryIntegral_support_independent (oriented n) K L η (fun _ ↦ hη) hK hL

-- The frontier used by the current is the actual topological hyperplane.
example {n : ℕ} (i : Fin (n+1)) : frontier (halfSpace i)={y : Model n | y i=0} :=
  BoundaryDomainCharts.frontier_halfSpace i

end BoundaryRegionsExample
