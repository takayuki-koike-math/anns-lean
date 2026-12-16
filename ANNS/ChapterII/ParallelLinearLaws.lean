module

public import ANNS.ChapterII.ParallelLinearFunctor
public import ANNS.ChapterII.ParallelLinearForget

/-! # ANNS II.3.65, II.3.73, II.3.83. Functoriality of de Rham cohomology with arbitrary coefficient maps. -/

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


open SheafModules.AbelianSupports

theorem ordinaryH_id (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    ordinaryH (f := 𝟙 M) (Rect.Hom.identity hc) hc hc A A contMDiff_id q x = x := by
  obtain ⟨z,rfl⟩ := (example_3_83 c hc A q).surjective x
  rw [ordinary,parallel_id,pullSheaf_id]

theorem compactH_id (q : ℕ) (x : CompactDeRham c hc A q) :
    compactH (f := 𝟙 M) (Rect.Hom.identity hc) hc hc A A contMDiff_id isProperMap_id q x = x := by
  obtain ⟨z,rfl⟩ := (example_3_73_abelian c hc A q).surjective x
  rw [compact,parallel_id,supportedPull_id]
  rfl

variable {W : TopCat.{0}} {J' R K : Type} [Group K] [TopologicalSpace K]
    {e : CousinData.Cocycle J' W K} {g : W ⟶ N}
    [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R] [ChartedSpace R W]
    [IsManifold 𝓘(ℝ,R) ∞ W] [T2Space W] [SigmaCompactSpace W] {t : ℕ}
    [DistribMulAction K (Fin t → ℂ)] [SMulCommClass K ℂ (Fin t → ℂ)]
    [ContinuousSMul K (Fin t → ℂ)] (Q : Rect.Hom d e g s t) (he : e.IsFlat)
    (L' : SmoothBundle.AdaptedCenters (E := R) (Fin t → ℂ) (e.NativeFiber (F := Fin t → ℂ) he))
    (hg : ContMDiff 𝓘(ℝ,R) 𝓘(ℝ,F) ∞ g)

theorem ordinaryH_comp (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    ordinaryH (f := g ≫ f) (P.comp Q hg.continuous) hc he A L' (hf.comp hg) q x =
      ordinaryH Q hd he D L' hg q (ordinaryH P hc hd A D hf q x) := by
  obtain ⟨z,rfl⟩ := (example_3_83 c hc A q).surjective x
  rw [ordinary,ordinary,ordinary,parallel_comp P hc hd A D hf Q he L' hg,pullSheaf_comp]

theorem compactH_comp (hf' : IsProperMap f) (hg' : IsProperMap g)
    (q : ℕ) (x : CompactDeRham c hc A q) :
    compactH (f := g ≫ f) (P.comp Q hg.continuous) hc he A L' (hf.comp hg)
        (hf'.comp hg') q x =
      compactH Q hd he D L' hg hg' q (compactH P hc hd A D hf hf' q x) := by
  obtain ⟨z,rfl⟩ := (example_3_73_abelian c hc A q).surjective x
  rw [compact,compact,compact,parallel_comp P hc hd A D hf Q he L' hg,
    supportedPull_comp f (pulls_compact f hf') _ g (pulls_compact g hg') _]
  rfl

end ANNS.ChapterII.LocalDeRham.LinearPull
