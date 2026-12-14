module

public import ANNS.ChapterI.FlatPrimalScalarDifferential
public import ANNS.ChapterI.SmoothSingularPeriodConsequences

/-! # I.8.43: actual primitives for nontrivial flat coefficients on contractible manifolds

The original native flat bundle is trivialized by the proved covering
transport construction. Scalar components use the proved general de
Rham theorem; no smooth contraction or global coordinate chart is input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.FlatPrimalDeRham
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ContractibleSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance contractibleNativeFormGroup : ∀ p,AddCommGroup (Primal.Forms A p) := fun _ ↦ inferInstance
local instance contractibleNativeFormModule : ∀ p,Module ℂ (Primal.Forms A p) := fun _ ↦ inferInstance

include D in
theorem contractible_primitive (p : ℕ) (α : Primal.Forms A (p+1)) (hα : d c hc A (p+1) α=0) :
    ∃ β : Primal.Forms A p,d c hc A p β=α := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  have hz (i : Fin r) : ManifoldDeRham.d D (p+1) (c.scalarComponentsEquiv hc A D (p+1) α i)=0 := by
    have he := congrFun (c.scalarComponentsEquiv_d hc A D (p+1) α) i
    rw [hα,map_zero] at he
    exact he.symm
  have hex (i : Fin r) := ManifoldDeRham.contractible_primitive D p
    (c.scalarComponentsEquiv hc A D (p+1) α i) (hz i)
  choose β hβ using hex
  refine ⟨(c.scalarComponentsEquiv hc A D p).symm β,?_⟩
  apply (c.scalarComponentsEquiv hc A D (p+1)).injective
  rw [c.scalarComponentsEquiv_d,LinearEquiv.apply_symm_apply]
  exact funext hβ

include D in
theorem contractible_positive_subsingleton (p : ℕ) : Subsingleton (Cohomology c hc A (p+1)) :=
  NonnegativeCohomology.subsingleton_of_primitives (d c hc A) (d_square c hc A) p
    (contractible_primitive c hc A D p)

end ANNS.FlatPrimalDeRham
