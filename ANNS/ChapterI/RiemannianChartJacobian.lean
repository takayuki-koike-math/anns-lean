module

public import ANNS.ChapterI.TangentRiemannianDensity
public import ANNS.ChapterI.RiemannianFrameChange

/-! # The actual inverse-chart Gram density obeys the Jacobian law

The overlap identity is derived from the manifold chain rule and the Gram
determinant calculation. The metric is evaluated at the same manifold point
on both sides; equality of the base points is handled explicitly.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle Matrix
open scoped ContDiff Manifold Bundle Classical

namespace ANNS.RiemannianDensity

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

theorem tangentGram_congr {x y : M} (h : x=y)
    (u : Fin n → TangentSpace 𝓘(ℝ,Fin n → ℝ) x)
    (v : Fin n → TangentSpace 𝓘(ℝ,Fin n → ℝ) y) (huv : ∀ i,u i=v i) :
    Matrix.gram ℝ u=Matrix.gram ℝ v := by
  subst y
  exact congrArg (Matrix.gram ℝ) (funext huv)

def coordinateDensity (c : OpenPartialHomeomorph M (Fin n → ℝ)) (y : Fin n → ℝ) : ℝ :=
  Real.sqrt (Matrix.gram ℝ
    (fun a ↦ ChartTangentMaps.inverseTangent c y (Pi.basisFun ℝ (Fin n) a))).det

theorem coordinateDensity_transition (c d : OpenPartialHomeomorph M (Fin n → ℝ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fin n → ℝ) ∞ M)
    {y : Fin n → ℝ} (hy : y ∈ (c.symm.trans d).source) :
    coordinateDensity c y=
      |(coordinateMatrix (fderiv ℝ (c.symm.trans d) y)).det| *
        coordinateDensity d (c.symm.trans d y) := by
  have hbase : c.symm y=d.symm (c.symm.trans d y) := (d.left_inv hy.2).symm
  have H := ChartTangentMaps.inverseTangent_transition c d hc hd hy
  have hgram := tangentGram_congr hbase
    (fun a ↦ ChartTangentMaps.inverseTangent c y (Pi.basisFun ℝ (Fin n) a))
    (fun a ↦ ChartTangentMaps.inverseTangent d (c.symm.trans d y)
      (fderiv ℝ (c.symm.trans d) y (Pi.basisFun ℝ (Fin n) a)))
    (fun a ↦ congrArg (fun L ↦ L (Pi.basisFun ℝ (Fin n) a)) H)
  unfold coordinateDensity
  rw [hgram,density_comp]

end ANNS.RiemannianDensity
