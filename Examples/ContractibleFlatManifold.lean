module

import ANNS.ChapterI.NativeContractibleCohomology

/-! I.8.43 for the original flat bundle, with no supplied contraction or frame. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Bundle ANNS
open scoped ContDiff Manifold

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ContractibleSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

example (p : ℕ) (α : BundleConnection.Primal.Forms A (p+1))
    (hα : FlatPrimalDeRham.d c hc A (p+1) α=0) :
    ∃ β : BundleConnection.Primal.Forms A p,FlatPrimalDeRham.d c hc A p β=α :=
  NativeContractible.primitive c hc A p α hα

example (p : ℕ) : Subsingleton (FlatPrimalDeRham.Cohomology c hc A (p+1)) :=
  NativeContractible.positive_subsingleton c hc A p

example (a : M) : FlatPrimalDeRham.Cohomology c hc A 0 ≃ₗ[ℂ] (Fin r → ℂ) :=
  NativeContractible.zeroEquiv c hc A a

example (a : M) (p : ℕ) : FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M (Fin r → ℂ) p :=
  NativeContractible.singularEquiv c hc A a p
