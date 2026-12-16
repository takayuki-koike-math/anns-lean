import ANNS.ChapterII.ParallelLinearAdjoint
import ANNS.ChapterII.ParallelLinearAdditive
import ANNS.ChapterII.ParallelLinearNaturality

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000


open LocalDeRham LocalDeRham.LinearPull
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
    [ContinuousSMul C (Fin s → ℂ)] {f : N ⟶ M}
    (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := F) (Fin s → ℂ) (d.NativeFiber (F := Fin s → ℂ) hd))

/- Different ranks and different structure groups. The map f need only be continuous. -/
example : Rect.Hom c d f r s ≃ₗ[ℂ] Arrows hc hd A D f :=
  homLinearEquiv hc hd A D f

example : Rect.Hom c d f r s ≃
    ((TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f).obj (system hc A) ⟶ system hd D) :=
  inverseEquiv hc hd A D f

variable (a : Arrows hc hd A D f)

example : IsIso (onInverse hc hd A D a) ↔ ∀ y, Function.Bijective (fiber hc hd A D a y) :=
  adjoint_iso_iff hc hd A D a

/- Now require smoothness to compute cohomology by pulling back forms. -/
variable (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
attribute [local instance] OrderedCech.has_ext OrderedCech.Comparison.enough

example (q : ℕ) (x : Comparison.Global (Parallel.sheaf c hc A) q) :
    ordinaryH (recover hc hd A D a) hc hd A D hf q (example_3_83_cech c hc A q x) =
      example_3_83_cech d hd D q (pullGlobal f (underlying hc hd A D a) q x) :=
  cech_recover hc hd A D a hf q x

example (h : IsProperMap f) (q : ℕ)
    (x : (AbelianSupports.H (Supports.compact M) q).obj (Parallel.sheaf c hc A)) :
    compactH (recover hc hd A D a) hc hd A D hf h q (example_3_73_abelian c hc A q x) =
      example_3_73_abelian d hd D q (AbelianSupports.supportedPull f
        (AbelianSupports.pulls_compact f h) (underlying hc hd A D a) q x) :=
  compact_recover hc hd A D a hf h q x
