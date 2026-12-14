module

public import ANNS.ChapterI.GreeneLineCoordinates

/-! # The canonical flat connection of the trivial complex line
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

theorem transition (j k : A.Index) (y : Chart n) :
    A.coefficientCover.dualFrameChange A.coefficientCover j k y =
    ContinuousLinearMap.id ℂ _ := by
  ext L v
  rw [dualFrameChange_apply]
  let e := Trivial.trivialization M (Fin 1 → ℂ)
  let : Trivialization.IsLinear ℂ e := inferInstance
  let x := (A.chart j).symm y
  change L (e.coordChangeL ℂ e x v) = L v
  rw [e.coordChangeL_apply e (show x ∈ e.baseSet ∩ e.baseSet from ⟨mem_univ _,mem_univ _⟩)]
  rw [e.mk_symm (show x ∈ e.baseSet from mem_univ _),
    e.apply_symm_apply (e.mem_target.mpr (show x ∈ e.baseSet from mem_univ _))]

theorem parallelFrames : BundleConnection.LocallyConstantFrames A := by
  intro j k
  simp only [transition]
  exact (IsLocallyConstant.iff_exists_open _).mpr fun y ↦
    ⟨univ,isOpen_univ,mem_univ _,fun _ _ ↦ rfl⟩

def connection : BundleConnection.Atlas A :=
  BundleConnection.locallyConstantAtlas A (parallelFrames A)

theorem flat (p : ℕ) :
    (BundleConnection.smoothDCLM (p := p+1) A (connection A)).comp
      (BundleConnection.smoothDCLM (p := p) A (connection A)) = 0 :=
  BundleConnection.locallyConstantAtlas_square A _ p


end FlatLine

end ANNS.GreeneWu
