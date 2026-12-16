module

public import ANNS.ChapterII.ParallelLinearForms
public import ANNS.ChapterII.LocalDRPullExt
public import ANNS.ChapterII.LocalDRGlobalCech

/-! # ANNS II.3.65, II.3.73, II.3.83. Compatibility with Ext and Čech cohomology for rectangular coefficient maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal
open OrderedCech OrderedCech.Comparison.BaseMap
open scoped ContDiff Manifold

variable {J L B C : Type} {M N : TopCat.{0}} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L N C}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [ChartedSpace F N] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
    {r s : ℕ} [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)]
    [DistribMulAction C (Fin s → ℂ)] [SMulCommClass C ℂ (Fin s → ℂ)]
    [ContinuousSMul C (Fin s → ℂ)] {f : N ⟶ M} (P : Rect.Hom c d f r s)
    (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))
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

theorem ordinary (q : ℕ) (x : Comparison.Hs (Parallel.sheaf c hc A) q) :
    ordinaryH P hc hd A D hf q (example_3_83 c hc A q x) =
      example_3_83 d hd D q (pullSheaf f (parallel P hc hd A D hf) q x) := by
  let φ := diagram P hc hd A D hf
  have e := φ.ext_natural (parallelIso c hc A) (parallelIso d hd D)
    (parallel P hc hd A D hf) (parallel_square P hc hd A D hf)
    (forms_primitives c hc A) (forms_primitives d hd D) q x
  exact (ordinary_square P hc hd A D hf q _).trans (congrArg
    (NativeOpenFlat.topCohomologyEquiv d hd D q) e.symm)

theorem global_cech (q : ℕ) (z : Comparison.Global (Parallel.sheaf c hc A) q) :
    ordinaryH P hc hd A D hf q (example_3_83_cech c hc A q z) =
      example_3_83_cech d hd D q (pullGlobal f (parallel P hc hd A D hf) q z) := by
  rw [example_3_83_compare,example_3_83_compare,ordinary,pullSheaf_global]

theorem cover_cech {ι : Type} {U : ι → Opens M} (h : iSup U = ⊤) (q : ℕ)
    (z : Comparison.Hc (Parallel.sheaf c hc A) U q) :
    ordinaryH P hc hd A D hf q
      (example_3_83 c hc A q (Comparison.kappa (Parallel.sheaf c hc A) q h z)) =
      example_3_83 d hd D q (Comparison.kappa (Parallel.sheaf d hd D) q (cover f h)
        (onCoh f (parallel P hc hd A D hf) U q z)) := by
  rw [ordinary,pullSheaf_kappa]

theorem refine_cech {ι τ : Type} {U : ι → Opens M} {V : τ → Opens N}
    (h : iSup U = ⊤) (k : iSup V = ⊤) (v : Refinement (Comparison.BaseMap.family f U) V)
    (q : ℕ) (z : Comparison.Hc (Parallel.sheaf c hc A) U q) :
    ordinaryH P hc hd A D hf q
      (example_3_83 c hc A q (Comparison.kappa (Parallel.sheaf c hc A) q h z)) =
      example_3_83 d hd D q (Comparison.kappa (Parallel.sheaf d hd D) q k
        (onH (Parallel.sheaf d hd D).obj v q (onCoh f (parallel P hc hd A D hf) U q z))) := by
  rw [ordinary,pullSheaf_refine f _ h k v]

end ANNS.ChapterII.LocalDeRham.LinearPull
