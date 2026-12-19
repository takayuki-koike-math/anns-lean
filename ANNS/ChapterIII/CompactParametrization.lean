module

public import ANNS.ChapterIII.ProperTestPull
public import ANNS.ChapterIII.PairedLebesgue

/-! # ANNS III.2.100. Real-coordinate integration on a single proper regular sheet over a compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

namespace ProperParam

open PotentialCurrent Hypersurface OneOne

variable (h : ProperParam F W Ω) {v' : H p → WithBot ℝ} {g : H n → ℝ}

variable {B : Set (H n)} (hc : IsCompact B) (hi : B ⊆ Ω)

def piece (h : ProperParam F W Ω) (hc : IsCompact B) (hi : B ⊆ Ω) : Piece p n where
  box := Atlas.Paired.join p ⁻¹' ((W : Set _) ∩ F ⁻¹' B)
  compact := (Atlas.Paired.join p).toHomeomorph.isCompact_preimage.mpr (h.proper B hc hi)
  F := F ∘ Atlas.Paired.join p
  L := fun z ↦ fderiv ℂ F (Atlas.Paired.join p z)
  w := fun _ ↦ 1
  point := fun _ hz ↦ ((h.sub.analytic _ hz.1).continuousAt.comp
    (Atlas.Paired.join p).continuous.continuousAt).continuousWithinAt
  frame := fun _ hz ↦ ((h.sub.analytic _ hz.1).fderiv.continuousAt.comp
    (Atlas.Paired.join p).continuous.continuousAt).continuousWithinAt
  weight := continuousOn_const
  nonneg := fun _ _ ↦ zero_le_one

def family (h : ProperParam F W Ω) (hc : IsCompact B) (hi : B ⊆ Ω) : Family p n := ⟨Unit,inferInstance,fun _ ↦ h.piece hc hi⟩

theorem inside : (h.family hc hi).Inside Ω :=
  fun _ _ hz ↦ hi hz.2

theorem admissible (hu : Potential W (u ∘ F)) :
    (h.family hc hi).Admissible u := by
  let P := h.piece hc hi
  let e := Atlas.Paired.join p
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  intro i
  change P.Admissible u
  constructor
  · have hv := ((paired_lebesgue p).restrict_preimage W.isOpen.measurableSet).quasiMeasurePreserving
    have hv' := hv.ae hu.finite
    apply (ae_restrict_iff' P.compact.measurableSet).mpr
    filter_upwards [(ae_restrict_iff' (e.continuous.measurable W.isOpen.measurableSet)).mp hv'] with z hz
    exact fun hw _ ↦ hz hw.1
  have hg : IntegrableOn ((realValue u ∘ F) ∘ e) P.box MeasureTheory.volume :=
    ((paired_lebesgue p).integrableOn_comp_preimage he).mpr
      ((hu.integrable.mono_set inter_subset_left).integrableOn_isCompact (h.proper B hc hi))
  exact hg.mul_continuousOn (J_continuous.comp_continuousOn P.frame) P.compact

end ProperParam

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
