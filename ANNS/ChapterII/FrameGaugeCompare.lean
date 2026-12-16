module

public import ANNS.ChapterII.FrameGaugeCompact

/-! # ANNS II.3.65, II.3.73. The cochain maps in the given frame agree with both derived comparisons. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Gauge

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B]
    [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)]
    [ContinuousSMul B (Fin 1 → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc)) (g : c.LocalFlatGauge ⊤)

open NativeIdentityCanonical NativeIdentityFlat Bundle
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

variable (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))


omit [T2Space M] in
theorem ordinary_square (q : ℕ) (x : (forms c hc A).Cohomology q) :
    scalarH c hc A g D q (NativeOpenFlat.topCohomologyEquiv c hc A q x) =
      scalarCohomologyEquiv c₀ hc₀ A₀ ht₀ D q (NativeOpenFlat.topCohomologyEquiv c₀ hc₀ A₀ q
        ((toLine c hc A g).induced q x)) := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem compact_square (L : CompactExhaustion M) (q : ℕ)
    (x : (forms c hc A).CompactCohomology q) :
    compactH c hc A g D L q (compactFormComparison c hc A q x) =
      scalarCompactEquiv c₀ hc₀ A₀ ht₀ D L q (compactFormComparison c₀ hc₀ A₀ q
        ((toLine c hc A g).inducedCompact q x)) := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem ordinary (q : ℕ) (x : (H M q).obj (constants M)) :
    scalarH c hc A g D q (frameOrdinary c hc A (frame c hc A g) q x) =
      scalarOrdinary c₀ hc₀ A₀ ht₀ D q x := by
  let u := (frameIso c hc A (frame c hc A g)).hom
  let φ := toLine c hc A g
  have e := φ.ordinary_map (forms_resolution c hc A) (forms_resolution c₀ hc₀ A₀)
    φ.onKernel φ.onKernel_ι.symm q ((H M q).map u x)
  have he : (H M q).map φ.onKernel ((H M q).map u x) =
      (H M q).map (identityFrameIso c₀ hc₀ A₀ ht₀).hom x := by
    rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
    exact congrArg (fun f ↦ (H M q).map f x) (frame_map c hc A g)
  rw [he] at e
  exact (ordinary_square c hc A g D q _).trans (congrArg
    (fun w ↦ scalarCohomologyEquiv c₀ hc₀ A₀ ht₀ D q (NativeOpenFlat.topCohomologyEquiv c₀ hc₀ A₀ q w)) e.symm)

theorem compact (L : CompactExhaustion M) (q : ℕ) (x : (Hc M q).obj (constants M)) :
    compactH c hc A g D L q (frameCompact c hc A (frame c hc A g) q x) =
      scalarCompact c₀ hc₀ A₀ ht₀ D L q x := by
  let u := (frameIso c hc A (frame c hc A g)).hom
  let φ := toLine c hc A g
  have e := φ.compact_map (forms_resolution c hc A) (forms_resolution c₀ hc₀ A₀)
    φ.onKernel φ.onKernel_ι.symm q ((Hc M q).map u x)
  have he : (Hc M q).map φ.onKernel ((Hc M q).map u x) =
      (Hc M q).map (identityFrameIso c₀ hc₀ A₀ ht₀).hom x := by
    rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
    exact congrArg (fun f ↦ (Hc M q).map f x) (frame_map c hc A g)
  rw [he] at e
  exact (compact_square c hc A g D L q _).trans (congrArg
    (fun w ↦ scalarCompactEquiv c₀ hc₀ A₀ ht₀ D L q (compactFormComparison c₀ hc₀ A₀ q w)) e.symm)

end ANNS.ChapterII.LocalDeRham.Gauge
