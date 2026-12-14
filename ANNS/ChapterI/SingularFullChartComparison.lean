module

public import ANNS.ChapterI.SingularEuclideanOpenComparison
public import ANNS.ChapterI.SingularHomeomorphCohomology
public import ANNS.ChapterI.ChartDeRhamComparison
public import ANNS.ChapterI.NativeOpenChartPoincare

/-! # Ordinary singular comparison on arbitrary coordinate domains

No contractibility hypothesis is imposed on the domain. The scalar global
chart result uses the original dual-form manifold complex. The local native
result permits a nontrivial ambient flat coefficient bundle.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle
open scoped ContDiff Manifold

namespace ANNS.ChartOpenForms

universe u
variable {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hs : c.source=univ)

def fullChartHomeomorph : M ≃ₜ ChartScalarReconstruction.targetOpen c where
  toFun x := ⟨c x,c.map_source (hs ▸ mem_univ x)⟩
  invFun y := c.symm y.val
  left_inv x := c.left_inv (hs ▸ mem_univ x)
  right_inv y := Subtype.ext (c.right_inv y.property)
  continuous_toFun := Continuous.subtype_mk (continuousOn_univ.mp (hs ▸ c.continuousOn)) _
  continuous_invFun := c.symm.continuousOn.comp_continuous continuous_subtypeVal (fun y ↦ y.property)

def ordinarySingularEquiv (p : ℕ) : ManifoldDeRham.Cohomology A p ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology M ℂ p :=
  ((cohomologyEquiv A c hc hs p).trans
    (SmallSingular.deRhamOrdinaryOpenEquiv (F := ℂ) (ChartScalarReconstruction.targetOpen c) p)).trans
      (AlgebraicTopology.singularHomeomorphEquiv ℂ (fullChartHomeomorph c hs) p)

end ANNS.ChartOpenForms

namespace ANNS.NativeOpenFlat
open BundleConnection.Primal

universe u
variable {E M : Type u} {ι G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (U : TopologicalSpace.Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source)

def chartOrdinarySingularEquiv (p : ℕ) : Cohomology c hc A U p ≃ₗ[ℂ]
    AlgebraicTopology.SingularCohomology U (Fin r → ℂ) p :=
  ((chartCohomologyEquiv c hc A U j hU p).trans
    (SmallSingular.deRhamOrdinaryOpenEquiv (F := Fin r → ℂ) (Open.domain A U j) p)).trans
      (AlgebraicTopology.singularHomeomorphEquiv (Fin r → ℂ) (chartHomeomorph c hc A U j hU) p)

end ANNS.NativeOpenFlat
