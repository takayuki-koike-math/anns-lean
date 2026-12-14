module

public import ANNS.ChapterI.BoundaryDomainStokes

/-! # Boundary integration is independent of the adapted oriented cover

The derivative coefficient obeys the actual mixed-chart determinant law.
Restriction to the same geometric region preserves this law, and global
Stokes therefore identifies the boundary sums from any two adapted covers.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ManifoldExteriorDerivative
open BoxFormStokes OrientedAtlasIntegral

variable {n : ℕ} {M A B : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    (c : A → OpenPartialHomeomorph M (Model n)) (d : B → OpenPartialHomeomorph M (Model n))

theorem derivativeCoefficients_mixed
    (hc : ∀ i,c i ∈ IsManifold.maximalAtlas 𝓘(ℝ,Model n) ∞ M)
    (hd : ∀ j,d j ∈ IsManifold.maximalAtlas 𝓘(ℝ,Model n) ∞ M)
    (η : Section (E := Model n) (M := M) n)
    (hη : ∀ j,ContDiffOn ℝ ∞ (coordinate (d j) η) (d j).target) :
    ∀ i j y,y ∈ ((c i).symm.trans (d j)).source →
      derivativeCoefficients c η i y=(fderiv ℝ ((c i).symm.trans (d j)) y).det •
        derivativeCoefficients d η j ((c i).symm.trans (d j) y) := by
  intro i j y hy
  unfold derivativeCoefficients
  rw [extDeriv_coordinate_transition _ _ (hc i) (hd j) η hy
    (((hη j).differentiableOn (by simp)).differentiableAt
      ((d j).open_target.mem_nhds ((d j).map_source hy.2)))]
  have hb : (Pi.basisFun ℝ (Fin (n+1)) : Fin (n+1) → Model n)=frame n := by
    ext k l
    simp [Pi.basisFun_apply,frame]
  have H := OrientedTopForm.pullback_coefficient (Pi.basisFun ℝ (Fin (n+1)))
    (extDeriv (coordinate (d j) η) ((c i).symm.trans (d j) y)).toAlternatingMap
      (fderiv ℝ ((c i).symm.trans (d j)) y).toLinearMap
  rw [hb] at H
  exact H

end ANNS.ManifoldExteriorDerivative

namespace ANNS.BoundaryDomainCharts
open BoxFormStokes OrientedAtlasIntegral ManifoldExteriorDerivative

variable {n : ℕ} {M A B : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℝ,Model n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {c : A → OpenPartialHomeomorph M (Model n)} {d : B → OpenPartialHomeomorph M (Model n)}
    {Ω : Set M} (R : BoundaryDomainCharts c Ω) (S : BoundaryDomainCharts d Ω)
    (C : OrientedCover c) (D : OrientedCover d)

theorem boundaryIntegral_change_cover (K : Compacts M)
    (η : Section (E := Model n) (M := M) n)
    (hc : ∀ i,ContDiffOn ℝ ∞ (coordinate (c i) η) (c i).target)
    (hd : ∀ j,ContDiffOn ℝ ∞ (coordinate (d j) η) (d j).target)
    (hK : ∀ x ∉ K,η x=0)
    (hpos : ∀ i j y,y ∈ ((c i).symm.trans (d j)).source →
      0 < (fderiv ℝ ((c i).symm.trans (d j)) y).det) :
    R.boundaryIntegral C K η=S.boundaryIntegral D K η := by
  rw [← R.stokes C K η hc hK,← S.stokes D K η hd hK]
  exact R.toRegionCharts.integral_change_cover volume C d S.toRegionCharts D K _ _
    (derivativeCoefficients_locallyIntegrable c η hc) (derivativeCoefficients_locallyIntegrable d η hd)
    (derivativeCoefficients_supported c η K.isCompact.isClosed hK)
    (derivativeCoefficients_supported d η K.isCompact.isClosed hK) hpos
    (derivativeCoefficients_mixed c d C.smooth D.smooth η hd)

end ANNS.BoundaryDomainCharts
