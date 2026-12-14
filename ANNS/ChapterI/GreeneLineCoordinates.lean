module

public import ANNS.ChapterI.GreeneLineCore
public import ANNS.ChapterI.GreeneExteriorExpansion

/-! # Flat unit line coordinates and the orthonormal gauge
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace FlatLine
open Module ExteriorSymbol ScalarLineForms ManifoldSimplexCurrents
open scoped ComplexConjugate
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a x : M} {p : ℕ} {U K : Set M} {f g : M → ℝ} {y : Chart n}

open ManifoldExteriorDerivative
attribute [local instance] Hodge.modelGroup Hodge.modelReal Hodge.modelComplex
  Hodge.oneGroup Hodge.oneReal Hodge.oneComplex Hodge.altGroup Hodge.altNorm Hodge.altComplex
variable (A : Centers n M)

def gauge : Hodge.Gauge 1 where
  toFun L := fun _ ↦ unitDualEquiv L
  invFun z := unitDualEquiv.symm (z 0)
  left_inv L := unitDualEquiv.symm_apply_apply L
  right_inv z := by
    funext i
    change unitDualEquiv (unitDualEquiv.symm (z 0)) = z i
    rw [unitDualEquiv.apply_symm_apply,Subsingleton.elim i 0]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ ↦ unitDualEquiv.continuous
  continuous_invFun := unitDualEquiv.symm.continuous.comp (continuous_apply _)

theorem formPair_gauge (b : Hodge.Frame n) (u v : Hodge.Column n 1 p) :
    Hodge.formPair b gauge u v = coefficientPair b p
      (scalarCoordinateEquiv (E := Chart n) v) (scalarCoordinateEquiv (E := Chart n) u) := by
  rw [Hodge.formPair,Fin.sum_univ_one]
  rfl

theorem column_apply (j : A.Index) (hy : y ∈ (A.chart j).target)
    (u : Hodge.Column n 1 p) (t : Fin p → Chart n) :
    scalar n p ((A.chart j).symm y)
      (((A.formCover (Fin p)).trivialization j).symmₗ ℂ ((A.chart j).symm y) u)
      (inverseTangent (A.chart j) y ∘ t) = scalarCoordinateEquiv (E := Chart n) u t := by
  let η := fun x ↦ ((A.formCover (Fin p)).trivialization j).symmₗ ℂ x u
  have he := A.formCover_coordinate (Fin p) η j hy
  have hu : ((A.formCover (Fin p)).trivialization j).linearMapAt ℂ ((A.chart j).symm y)
      (η ((A.chart j).symm y)) = u :=
    ((A.formCover (Fin p)).trivialization j).linearMapAt_symmₗ
      ((A.formCover (Fin p)).source_subset j ((A.chart j).map_target hy)) _
  have ht := congrArg (fun z ↦ scalarCoordinateEquiv (E := Chart n) (p := p) z t) (hu.symm.trans he)
  dsimp only [scalarCoordinateEquiv,ContinuousLinearEquiv.trans_apply] at ht
  rw [ContinuousLinearEquiv.symm_apply_apply,ScalarLineForms.scalarFormEquiv_apply,
    ScalarLineForms.scalarFormEquiv_apply,dualFormCoordinate_apply] at ht
  change _ = η ((A.chart j).symm y) (inverseTangent (A.chart j) y ∘ t)
    ((trivializationAt (Fin 1 → ℂ) (Line M) (A.point j)).symmL ℂ
      ((A.chart j).symm y) (fun _ ↦ 1)) at ht
  simp only [Line,Trivial.fiberBundle_trivializationAt',Trivial.symmL_trivialization,
    ContinuousLinearMap.id_apply] at ht
  exact ht.symm


end FlatLine

end ANNS.GreeneWu
