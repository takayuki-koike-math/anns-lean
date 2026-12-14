module

public import ANNS.ChapterI.LocalFlatGaugeScalarEquiv

/-! # The actual local parallel-frame equivalence commutes with the actual differential -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle.LocalFlatGauge
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] {c : Cocycle ι M G} {U : Opens M}
    (g : LocalFlatGauge c U) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))


variable (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ)
    (((NativeIdentityCanonical.cocycle M 1)).NativeFiber (F := Fin 1 → ℂ) (NativeIdentityCanonical.flat M 1)))

theorem flatScalar_d_coordinate (p : ℕ) (η : Primal.Open.Space A U p) (i : Fin r)
    (a : OpenPartialHomeomorph M E) (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    {y : E} (hy : y ∈ ManifoldExteriorDerivative.openCoordinateDomain U a) :
    ManifoldExteriorDerivative.coordinate a (g.flatScalarSection hc (NativeOpenFlat.d c hc A U p η).val i) y=
      extDeriv (ManifoldExteriorDerivative.coordinate a (g.flatScalarSection hc η.val i)) y := by
  have he : ManifoldExteriorDerivative.coordinate a (g.flatScalarSection hc η.val i)=
      (fun z ↦ ScalarVectorForms.component E r p i (g.flatPrimalCoordinate hc a η.val z)) :=
    funext (g.flatScalar_coordinate hc η.val i a)
  rw [g.flatScalar_coordinate,g.flatPrimalCoordinate_open_d_any hc A a ha η hy,he,
    ScalarVectorForms.extDeriv_component E r p i _
      (((g.flatPrimalCoordinate_smoothOn_any hc A a ha η).contDiffAt
        ((ManifoldExteriorDerivative.openCoordinateDomain U a).isOpen.mem_nhds hy)).differentiableAt (by simp))]

theorem toScalarComponents_d (p : ℕ) (η : Primal.Open.Space A U p) (i : Fin r) :
    g.toScalarComponents hc A D (NativeOpenFlat.d c hc A U p η) i=
      NativeOpenFlat.d (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D U p (g.toScalarComponents hc A D η i) := by
  apply Primal.Open.coordinate_ext D U
  intro j y hy
  apply (ScalarPrimalForms.formEquiv E (Fin (p+1))).injective
  rw [← NativeIdentityFlat.scalar_coordinate (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D (NativeIdentityCanonical.transitions M 1) _ j hy.1,
    ← NativeIdentityFlat.scalar_coordinate (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D (NativeIdentityCanonical.transitions M 1) _ j hy.1,
    scalarSection_toScalarComponents,NativeIdentityFlat.toScalar_open_d_coordinate (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D (NativeIdentityCanonical.transitions M 1) U _ j hy,
    scalarSection_toScalarComponents]
  exact g.flatScalar_d_coordinate hc A p η i (D.chart j) (D.modelCover.chart_smooth j) hy

theorem scalarComponentsEquiv_d (p : ℕ) (η : Primal.Open.Space A U p) :
    g.scalarComponentsEquiv hc A D (p+1) (NativeOpenFlat.d c hc A U p η)=
      (fun i ↦ NativeOpenFlat.d (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) D U p (g.scalarComponentsEquiv hc A D p η i)) :=
  funext (g.toScalarComponents_d hc A D p η)

end ANNS.CousinData.Cocycle.LocalFlatGauge
