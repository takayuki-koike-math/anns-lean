module

public import ANNS.ChapterII.PeriodEdgeSmooth
public import ANNS.ChapterII.PeriodEdgeRestriction
public import ANNS.ChapterII.ScalarSignComparison
public import ANNS.ChapterI.NativeIdentityOpenPeriodCochain

/-! # ANNS II.3.81–84. Integration on the signed Čech double complex. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.CechPeriod

open scoped ContDiff Manifold Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open OrderedCech.TopologicalComparison OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {M : TopCat.{0}} {ι : Type} (U : ι → Opens M)

open SmoothSingular
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

open Bundle NativeIdentityFlat NativeIdentityCanonical
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))


def intoOpen {q : ℕ} (t : Fin (q+1) → ι) :
    (intersection (smooth U E) t : SSet) ⟶
      subsetSimplicial E M (NativeCechForms.intersection U t : Set M) :=
  SSet.Subcomplex.homOfLE (SimplicialOpen.localized_intersection (subcomplex E M).ι U t).ge

def period (p q : ℕ) : NativeCechForms.Cochain (atlas M 1 E) U p q →ₗ[ℤ]
    Cochain (smooth U E) ℂ p q where
  toFun b t := Integral.SimplicialCochains.pullback ℂ (intoOpen U E t) p
    (openPeriodCochain (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1) D
      (NativeCechForms.intersection U t) p (b t))
  map_add' a b := by funext t; simp only [Pi.add_apply, map_add]
  map_smul' z a := by funext t; simp only [RingHom.id_apply,Pi.smul_apply,map_zsmul]

theorem period_d (p q : ℕ) (a : NativeCechForms.Cochain (atlas M 1 E) U p q) :
    period U E D (p+1) q (NativeCechForms.differential (atlas M 1 E)
      ((cocycle M 1).nativePrimalConnection (flat M 1) (atlas M 1 E)) U p q a) =
      differential (smooth U E) ℂ p q (period U E D p q a) := by
  funext t
  let V := NativeCechForms.intersection U t
  let L := openPeriodCochain (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1) D V
  change Integral.SimplicialCochains.pullback ℂ (intoOpen U E t) (p+1)
    (L (p+1) (NativeOpenFlat.d (cocycle M 1) (flat M 1) (atlas M 1 E) V p (a t))) = _
  unfold L
  rw [openPeriodCochain_d,← coefficient_d,Integral.SimplicialCochains.pullback_differential]
  rfl

theorem period_δ (p q : ℕ) (a : NativeCechForms.Cochain (atlas M 1 E) U p q) :
    period U E D p (q+1) (NativeCechForms.coboundary (atlas M 1 E) U p q a) =
      coboundary (smooth U E) ℂ p q (period U E D p q a) := by
  funext t
  change Integral.SimplicialCochains.pullback ℂ (intoOpen U E t) p
    (openPeriodCochain (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1) D
    (NativeCechForms.intersection U t) p (NativeCechForms.coboundary (atlas M 1 E) U p q a t)) = _
  rw [NativeCechForms.coboundary_apply,map_sum,map_sum,coboundary_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,openPeriodCochain_restriction]
  rfl

def periodHom : Hom (forget (NativeCechFlat.signedDiagram (cocycle M 1) (flat M 1)
      (atlas M 1 E) U)) (signedDiagram (smooth U E) ℂ) where
  component p q := period U E D q p
  horizontal p q := period_δ U E D q p
  vertical p q x := by
    change period U E D (q+1) p ((-1 : ℂ)^p • NativeCechForms.differential (atlas M 1 E)
        ((cocycle M 1).nativePrimalConnection (flat M 1) (atlas M 1 E)) U q p x) =
      (-1 : ℤ)^p • differential (smooth U E) ℂ q p (period U E D q p x)
    have hh (b : NativeCechForms.Cochain (atlas M 1 E) U (q+1) p) :
        ((-1 : ℂ)^p) • b = (-1 : ℤ)^p • b := by
      rw [← Int.cast_smul_eq_zsmul ℂ]
      simp
    rw [hh,map_zsmul,period_d]

end ANNS.ChapterII.CechPeriod
