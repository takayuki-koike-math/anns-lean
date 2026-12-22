module

public import ANNS.ChapterIII.UniformDirMeasure

/-! # ANNS III.2.176. Dirichlet change of variables for integrable functions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : X → E}

theorem integrable_symm (ho : MeasurableSet U) (hu : U ⊆ (D.c i).target)
    (hm : AEStronglyMeasurable u (D.μ.restrict ((D.c i).symm '' U))) :
    IntegrableOn u ((D.c i).symm '' U) D.μ ↔
      IntegrableOn (fun z => D.ρ i z • u ((D.c i).symm z)) U := by
  unfold IntegrableOn
  rw [restrict_symm ho hu] at hm ⊢
  rw [integrable_map_measure hm (inverse_meas ho hu),area,
    integrable_withDensity_iff_integrable_smul₀' (density_meas ho hu).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem ho] with z hz
  rw [ENNReal.toReal_ofReal (pos (hu hz)).le]
  rfl

theorem integral_symm (ho : MeasurableSet U) (hu : U ⊆ (D.c i).target)
    (hm : AEStronglyMeasurable u (D.μ.restrict ((D.c i).symm '' U))) :
    ∫ y in (D.c i).symm '' U, u y ∂D.μ =
    ∫ z in U, D.ρ i z • u ((D.c i).symm z) := by
  rw [restrict_symm ho hu] at hm ⊢
  rw [integral_map (inverse_meas ho hu) hm,area,
    integral_withDensity_eq_integral_toReal_smul₀ (density_meas ho hu).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun ho
  intro z hz
  dsimp only
  rw [ENNReal.toReal_ofReal (pos (hu hz)).le]

theorem ae_symm (ho : MeasurableSet U) (hu : U ⊆ (D.c i).target)
    {P : X → Prop} (h : ∀ᵐ x ∂D.μ.restrict ((D.c i).symm '' U), P x) :
    ∀ᵐ z ∂MeasureTheory.volume.restrict U, P ((D.c i).symm z) := by
  rw [restrict_symm ho hu] at h
  rw [← ae_area ho hu]
  exact ae_of_ae_map (inverse_meas ho hu) h

end Surface

end ANNS.ChapterIII.Uniformization
