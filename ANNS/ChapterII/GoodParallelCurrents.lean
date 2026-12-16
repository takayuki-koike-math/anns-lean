module

public import ANNS.ChapterII.GoodParallelGeneral
public import ANNS.ChapterI.NativeGeneralIntegration
public import ANNS.ChapterI.FlatBundleGeometricCurrents

/-! # II.3.83. Integration into geometric currents and nontrivial flat coefficients -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace ANNS.ChapterII.OrderedCech.Parallel
open BundleConnection.Primal NativeCechForms NativeCechFlat

variable {J B : Type} {M : TopCat.{0}} {d : ℕ} [ChartedSpace (Fin d → ℝ) M] [IsManifold 𝓘(ℝ,(Fin d → ℝ)) ∞ M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := (Fin d → ℝ)) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {ι : Type} (U : ι → Opens M)

open Comparison

open TopologicalComparison ANNS.SimplicialStars
variable [T2Space M] [SigmaCompactSpace M]

open NativeFixedIntegration
variable {κ : Type} (T : Triangulation M κ)
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance testsAdd : ∀ p, AddCommGroup (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance testsModule : ∀ p, Module ℂ (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance testsTopology : ∀ p, TopologicalSpace (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance
local instance testsAction : ∀ p, ContinuousSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun p ↦ (A.formCover (Fin p)).testSpace_continuousSMul_complex K
local instance testsConst : ∀ p, ContinuousConstSMul ℂ (FlatBundleCurrents.Tests A K p) :=
  fun _ ↦ inferInstance

abbrev geometric (p : ℕ) :=
  FlatBundleCurrents.GeometricCohomology A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) K d p

def integrateAll (p : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ] geometric c hc A K p := by
  by_cases hp : p ≤ d
  · exact (generalIntegrationEquiv c hc A O K p (d-p) (by omega)).trans
      (ContinuousDualComplex.integerUnsignedEquivAt _ _ d (d-p) p (by omega)).symm
  · have : Subsingleton (geometric c hc A K p) :=
      FlatBundleCurrents.geometric_above A (c.nativeConnection hc A)
        (c.nativeConnection_parallel hc A) K d p (by omega)
    have := primalSpace_above c hc A ⊤ p (by omega)
    exact (NativeOpenFlat.topCohomologyEquiv c hc A p).symm.trans
      (LinearEquiv.ofSubsingleton _ _)

def example_3_83_currents (p : ℕ) :
    Hs (sheaf c hc A) p ≃+ geometric c hc A K p :=
  (example_3_83 c hc A T p).symm.trans (integrateAll c hc A O K p).toAddEquiv

theorem example_3_83_chain (p : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A p) :
    example_3_83_currents c hc A T O K p
      (globalMap (sheaf c hc A) p (example_3_83_cech c hc A T p x)) =
        integrateAll c hc A O K p x := by
  rw [example_3_83_compare,example_3_83_currents,AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply]
  rfl

end ANNS.ChapterII.OrderedCech.Parallel
