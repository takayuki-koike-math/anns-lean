module

public import ANNS.ChapterIII.UniformDirSurface

/-! # ANNS III.2.176. Conformal density in ordinary complex coordinates. -/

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

def ρ (D : Surface A) (i : X) (z : ℂ) : ℝ :=
  HodgeVolume.factor D.g (D.b.coord i) (plane.symm z)

theorem pos (hz : z ∈ (D.c i).target) : 0 < D.ρ i z :=
  HodgeVolume.factor_pos D.g (D.b.admitted i) hz.2

theorem smooth (D : Surface A) (i : X) : ContDiffOn ℝ ∞ (D.ρ i) (D.c i).target :=
  (HodgeVolume.factor_smooth D.g (D.b.admitted i)).comp
    (plane.symm.contDiff.restrict_scalars ℝ).contDiffOn (fun _ h => h.2)

theorem eval (D : Surface A) (i x : X) :
    D.ρ i (D.c i x) = HodgeVolume.factor D.g (D.b.coord i) (D.b.coord i x) := by
  unfold ρ
  rw [show D.c i x = plane (D.b.coord i x) from rfl,plane.symm_apply_apply]

theorem change (hi : x ∈ (D.c i).source) (hj : x ∈ (D.c j).source) :
    D.ρ i (D.c i x) = ‖jac D.b i j x‖ ^ 2 * D.ρ j (D.c j x) := by
  have h := Atlas.Pure.at_point (show x ∈ (D.b.coord i).source from hi.1)
    (show x ∈ (D.b.coord j).source from hj.1)
  have hf := ((Atlas.Pure.transition (D.b.admitted i) (D.b.admitted j)).forward _ h).differentiableAt
  have he : (fderiv ℝ (Atlas.Pure.between (D.b.coord i) (D.b.coord j))
      (D.b.coord i x)).det = ‖jac D.b i j x‖ ^ 2 := Jacobian.formula_124 hf
  rw [eval,eval,HodgeVolume.factor_change D.g (D.b.admitted i) (D.b.admitted j) h,
    he,abs_of_nonneg (sq_nonneg _)]
  change _ * HodgeVolume.factor _ _ (D.b.coord j ((D.b.coord i).symm (D.b.coord i x))) = _
  rw [(D.b.coord i).left_inv hi.1]

theorem jac_ne (hi : x ∈ (D.c i).source) (hj : x ∈ (D.c j).source) : jac D.b i j x ≠ 0 := by
  intro h
  have hp := pos ((D.c i).map_source hi)
  rw [change hi hj,h] at hp
  simp at hp

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

theorem volume_image (hU : MeasurableSet U) (hu : U ⊆ (D.c i).target) :
    D.μ ((D.c i).symm '' U) = ∫⁻ z in U, ENNReal.ofReal (D.ρ i z) := by
  have he : MeasurableEmbedding ⇑plane.symm :=
    plane.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hm : MeasurePreserving ⇑plane.symm MeasureTheory.volume MeasureTheory.volume :=
    (volume_preserving_funUnique (Fin 1) ℂ).symm _
  have ht : plane.symm '' U ⊆ (D.b.coord i).target :=
    image_subset_iff.mpr fun _ h => (hu h).2
  change D.μ (((D.b.coord i).symm ∘ plane.symm) '' U) = _
  rw [image_comp,HodgeVolume.dV_image D.g (D.b.admitted i) (he.measurableSet_image' hU) ht,
    ← hm.setLIntegral_comp_emb he]
  rfl

end Surface

end ANNS.ChapterIII.Uniformization
