module

public import ANNS.ChapterII.SmoothPullForms
public import ANNS.ChapterII.LocalDRPullExt
public import ANNS.ChapterII.LocalDRGlobalCech

/-! # ANNS II.3.65, II.3.73, II.3.83. Naturality of the flat de Rham comparison for every smooth base map. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Pull

open FunctionRegularity SheafModules BundleConnection.Primal
open OrderedCech OrderedCech.Comparison.BaseMap
open scoped ContDiff Manifold

variable {J L B : Type} {M N : TopCat.{0}} [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L N B}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
    {r : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] {f : N ⟶ M} (P : FlatMaps.Along c d f)
    (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough


def ordinaryH (q : ℕ) : FlatPrimalDeRham.Cohomology c hc A q →ₗ[ℂ]
    FlatPrimalDeRham.Cohomology d hd D q :=
  NonnegativeCohomology.cohomologyMap (FlatPrimalDeRham.d c hc A) (FlatPrimalDeRham.d_square c hc A)
    (FlatPrimalDeRham.d d hd D) (FlatPrimalDeRham.d_square d hd D) (globalForms P hc hd A D hf)
    (globalForms_d P hc hd A D hf) q

omit [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem ordinary_square (q : ℕ) (x : (forms c hc A).Cohomology q) :
    ordinaryH P hc hd A D hf q (NativeOpenFlat.topCohomologyEquiv c hc A q x) =
      NativeOpenFlat.topCohomologyEquiv d hd D q ((diagram P hc hd A D hf).induced q x) := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

omit [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem onTop (q : ℕ) (x : NativeOpenFlat.Cohomology c hc A ⊤ q) :
    ordinaryH P hc hd A D hf q (NativeOpenFlat.topCohomologyEquiv c hc A q x) =
      NativeOpenFlat.topCohomologyEquiv d hd D q (P.onTop hc hd A D hf q x) :=
  ordinary_square P hc hd A D hf q x

theorem ordinary (q : ℕ) (x : Comparison.Hs (Parallel.sheaf c hc A) q) :
    ordinaryH P hc hd A D hf q (example_3_83 c hc A q x) =
      example_3_83 d hd D q (pullSheaf f (parallel P hc hd A D hf) q x) := by
  let φ := diagram P hc hd A D hf
  have e := φ.ext_natural (parallelIso c hc A) (parallelIso d hd D)
    (parallel P hc hd A D hf) (parallel_square P hc hd A D hf)
    (forms_primitives c hc A) (forms_primitives d hd D) q x
  exact (ordinary_square P hc hd A D hf q _).trans (congrArg
    (NativeOpenFlat.topCohomologyEquiv d hd D q) e.symm)

end ANNS.ChapterII.LocalDeRham.Pull
