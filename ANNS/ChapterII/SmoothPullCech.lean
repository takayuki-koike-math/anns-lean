module

public import ANNS.ChapterII.SmoothPullOrdinary

/-! # ANNS II.3.65, II.3.73, II.3.83. Čech naturality on every cover, every refinement and the colimit. -/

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

end ANNS.ChapterII.LocalDeRham.Pull
