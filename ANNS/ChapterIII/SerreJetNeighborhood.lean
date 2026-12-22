module

public import ANNS.ChapterIII.SerreCompactCoordinate
public import ANNS.ChapterI.SmoothFunctionMontel

/-! # ANNS III.2.132. Uniform jet control on one neighbourhood (I.6.41). -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology Bornology ANNS.SmoothFunctions
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} (hU : IsOpen U) (K : CompactCover U)

theorem jet_control_equicontinuous (j m : ℕ)
    (hK : K.sets j ⊆ interior (K.sets (j+1)))
    {B : Set (Space hU K)} (hB : ∀ f ∈ B, seminorm hU K (j+1,m+1) f < 1) :
    Equicontinuous (fun f : B ↦ (jetLinearMap hU K j m f.val : K.sets j → E [×m]→L[ℝ] ℂ)) := by
  intro x
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  let k := j + 1
  have hk : K.sets k ∈ 𝓝 x.val := mem_interior_iff_mem_nhds.mp (hK x.property)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hk
  let C : ℝ := 1
  have hC : 0 < C := one_pos
  have hb : ∀ f ∈ B, seminorm hU K (k,m+1) f < C := hB
  refine ⟨min r (ε / C), lt_min hr (div_pos hε hC), ?_⟩
  intro y hy f
  have hyr : y.val ∈ Metric.ball x.val r := (lt_min_iff.mp hy).1
  have hu : Metric.ball x.val r ⊆ U := hball.trans (K.subset k)
  have hd : ∀ z ∈ Metric.ball x.val r, HasFDerivWithinAt
      (iteratedFDerivWithin ℝ m f.val.val U)
      (fderivWithin ℝ (iteratedFDerivWithin ℝ m f.val.val U) U z)
      (Metric.ball x.val r) z := by
    intro z hz
    exact (((f.val.property.1.differentiableOn_iteratedFDerivWithin (m := m)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) hU.uniqueDiffOn z (hu hz)).hasFDerivWithinAt).hasFDerivAt
        (hU.mem_nhds (hu hz))).hasFDerivWithinAt
  have hd_bound : ∀ z ∈ Metric.ball x.val r,
      ‖fderivWithin ℝ (iteratedFDerivWithin ℝ m f.val.val U) U z‖ ≤ C := by
    intro z hz
    rw [norm_fderivWithin_iteratedFDerivWithin]
    exact (norm_jet_le_seminorm hU K k (m + 1) f.val (hball hz)).trans (hb f.val f.property).le
  have hmean := (convex_ball x.val r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hd hd_bound (Metric.mem_ball_self hr) hyr
  have hsmall : C * ‖y.val - x.val‖ < ε := by
    apply (lt_div_iff₀' hC).mp
    simpa only [Subtype.dist_eq, dist_eq_norm] using (lt_min_iff.mp hy).2
  have hmean' : dist (jetLinearMap hU K j m f.val x) (jetLinearMap hU K j m f.val y) ≤
      C * ‖y.val - x.val‖ := by
    rw [dist_eq_norm']
    exact hmean
  exact hmean'.trans_lt hsmall

theorem jet_control_compact_closure [FiniteDimensional ℝ E]
    (j m : ℕ) (hK : K.sets j ⊆ interior (K.sets (j+1)))
    {B : Set (Space hU K)} (hb : ∀ f ∈ B, seminorm hU K (j,m) f < 1)
    (hB : ∀ f ∈ B, seminorm hU K (j+1,m+1) f < 1) :
    IsCompact (closure (jetLinearMap hU K j m '' B)) := by
  classical
  let := finiteDimensional_jet (Module.finBasis ℝ E) m
  have he := jet_control_equicontinuous hU K j m hK hB
  apply compact_closure_of_equicontinuous
  · let pick : (jetLinearMap hU K j m '' B) → B := fun f ↦
      ⟨f.property.choose, f.property.choose_spec.1⟩
    have hp (f : jetLinearMap hU K j m '' B) : jetLinearMap hU K j m (pick f).val = f.val :=
      f.property.choose_spec.2
    have H := he.comp pick
    simpa only [Function.comp_def, hp] using H
  · let C : ℝ := 1
    refine ⟨Metric.closedBall 0 C, isCompact_closedBall 0 C, ?_⟩
    rintro _ ⟨f, hf, rfl⟩ x
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((jetLinearMap hU K j m f).norm_coe_le_norm x).trans (hb f hf).le

end ANNS.ChapterIII.SupportDuality
