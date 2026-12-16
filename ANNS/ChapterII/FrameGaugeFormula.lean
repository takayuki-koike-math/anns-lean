module

public import ANNS.ChapterII.FrameGaugeCompare
public import ANNS.ChapterII.FrameGaugeCurrents
public import ANNS.ChapterII.LocalDRFormula86
public import ANNS.ChapterII.LocalDRScalar73

/-! # ANNS II.3.65, II.3.73. Trivial lines in arbitrary native coordinates and a chosen flat frame. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Gauge

open FunctionRegularity SheafModules NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] [DistribMulAction B (Fin 1 → ℂ)]
    [SMulCommClass B ℂ (Fin 1 → ℂ)] [ContinuousSMul B (Fin 1 → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

open NativeIdentityFlat Bundle
variable (g : c.LocalFlatGauge ⊤)
    (D : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

open NativeIdentityCanonical
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 (Fin n → ℝ)
local notation "ht₀" => transitions M 1

def scalarCurrents (q : ℕ) :
    (H M q).obj (constants M) ≃ₗ[ℂ] ManifoldCurrents.GeometricCohomology D K n q :=
  ((H M q).mapIso (frameIso c hc A (frame c hc A g))).toLinearEquiv.trans
    ((example_3_65_currents c hc A O K q).trans (Tests.lf c hc A g D K n q).symm)

def formula86 (q : ℕ) :
    ManifoldDeRham.Cohomology D q ≃ₗ[ℂ] ManifoldCurrents.GeometricCohomology D K n q :=
  (scalarH c hc A g D q).symm.trans
    ((formula85 c hc A O K q).trans (Tests.lf c hc A g D K n q).symm)

def formula86_currents (q : ℕ) :
    AlgebraicTopology.SingularCohomology M ℂ q ≃ₗ[ℂ]
      ManifoldCurrents.GeometricCohomology D K n q :=
  (formula86_forms c₀ hc₀ A₀ ht₀ D q).trans (formula86 c hc A O K g D q)

theorem formula86_apply (q : ℕ) (x : (H M q).obj (constants M)) :
    formula86 c hc A O K g D q (scalarOrdinary c₀ hc₀ A₀ ht₀ D q x) =
      scalarCurrents c hc A O K g D q x := by
  rw [← ordinary c hc A g D]
  simp only [formula86,frameOrdinary,scalarCurrents,
    formula85,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem formula86_commutes (q : ℕ) (x : (H M q).obj (constants M)) :
    formula86_currents c hc A O K g D q (constantsSingular c₀ hc₀ A₀ ht₀ D q x) =
      scalarCurrents c hc A O K g D q x := by
  rw [formula86_currents,LinearEquiv.trans_apply,formula86_forms_apply,formula86_apply]

theorem formula86_integration (q p : ℕ) (h : q+p=n)
    (x : FlatPrimalDeRham.Cohomology c hc A q) :
    Tests.lf c hc A g D K n q
      (formula86 c hc A O K g D q (scalarH c hc A g D q x)) =
    globalGeometricCohomologyMap c hc A O K q p h x := by
  rw [formula86,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply,formula85_apply c hc A O K q p h]

variable (L : CompactExhaustion M)

def scalarCompactCurrents (q : ℕ) :
    (Hc M q).obj (constants M) ≃ₗ[ℂ] ManifoldCompactCurrent.IntegerCohomology D n q :=
  ((Hc M q).mapIso (frameIso c hc A (frame c hc A g))).toLinearEquiv.trans
    ((example_3_73_currents c hc A O K q).trans (Tests.full c hc A g D n q).symm)

def formula73_scalar (q : ℕ) :
    ManifoldCompactDeRham.Cohomology D L q ≃ₗ[ℂ] ManifoldCompactCurrent.IntegerCohomology D n q :=
  (compactH c hc A g D L q).symm.trans
    ((formula73 c hc A O K q).trans (Tests.full c hc A g D n q).symm)

theorem formula73_scalar_apply (q : ℕ) (x : (Hc M q).obj (constants M)) :
    formula73_scalar c hc A O K g D L q (scalarCompact c₀ hc₀ A₀ ht₀ D L q x) =
      scalarCompactCurrents c hc A O K g D q x := by
  rw [← compact c hc A g D]
  simp only [formula73_scalar,frameCompact,
    scalarCompactCurrents,formula73,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem formula73_scalar_integration (q : ℕ) (x : CompactDeRham c hc A q) :
    compactCurrentComparison c hc A q (Tests.full c hc A g D n q
      (formula73_scalar c hc A O K g D L q (compactH c hc A g D L q x))) =
    (integration c hc A O K).inducedCompact q ((compactFormComparison c hc A q).symm x) := by
  rw [formula73_scalar,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,formula73_apply]

end ANNS.ChapterII.LocalDeRham.Gauge
