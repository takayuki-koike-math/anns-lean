module

public import ANNS.ChapterIII.RegularMassMajorant

/-! # ANNS III.2.96. Quantitative local total variation of a pulled back form. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Positivity Bidegree Bidegree.Frame
open scoped Matrix
variable {W : Set (H n →L[ℂ] H p)} {L : H n →L[ℂ] H p} {M : H p →L[ℂ] H n}
open Slicing MeasureTheory
open scoped ENNReal
variable {X Y : Type} {S : Set X} {T : Set Y} {π : X → Y} {w : X → ℂ} {c : ℂ}
open ComplexGeometry.AnalyticGeometry.Integration
open Atlas.Paired
variable {r : ℝ} {g : X → H n}
variable {ι : Type} {v : X → ℝ} {d : ℝ}
variable [TopologicalSpace X] {e : OpenPartialHomeomorph X (Model p)}
    {G : H p → H n} {D : Set X}
open OrientedAtlasIntegral
variable {e : ι → OpenPartialHomeomorph X (Model p)} {u : ι → X → ℝ}
  {P Q : ι → Model p → ℝ} {b : ι → Model p → ℂ} {M : ℝ}

/-- The absolute integral of the density over a subset of the regular part. -/
def variation (e : ι → OpenPartialHomeomorph X (Model p)) (u : ι → X → ℝ)
    (b : ι → Model p → ℂ) (D : Set X) (i : ι) : ℝ :=
  ∫ z in (e i).target ∩ (e i).symm ⁻¹' D, ‖weighted e u b i z‖

theorem variation_nonneg (e : ι → OpenPartialHomeomorph X (Model p))
    (u : ι → X → ℝ) (b : ι → Model p → ℂ) (D : Set X) (i : ι) :
    0 ≤ variation e u b D i := integral_nonneg fun _ => norm_nonneg _

namespace Weights

theorem variation_bound (H : Weights e u) (Q : ∀ i, View (e i) S g)
    (ha : Control A p) (hi : InjOn g S)
    (hd : IsClosed D) (hs : D ⊆ S) (hm : MapsTo g D (A ∩ closedBall x r))
    (hr : 0 ≤ r) (hc : 0 ≤ M)
    (hf : ∀ i, LocallyIntegrableOn (b i) (e i).target volume)
    (hb : ∀ i z, z ∈ (e i).target → (e i).symm z ∈ D →
      ‖b i z‖ ≤ M * J ((Q i).sheet.frame z)) :
    Summable (variation e u b D) ∧
      (∑' i, variation e u b D i) ≤ M * (ha.rate * r^(p*2)) := by
  obtain ⟨hp,hv⟩ := H.local_majorant Q ha hi hd hs hm hr
  have ht := hp.scale hc
  have he (i) : variation e u b D i ≤ ∫ z, M * localMass Q u D i z := by
    have hz : MeasurableSet ((e i).target ∩ (e i).symm ⁻¹' D) := by
      rw [show (e i).target ∩ (e i).symm ⁻¹' D =
        (e i).target \ ((e i).target ∩ (e i).symm ⁻¹' Dᶜ) by ext; simp]
      exact (e i).open_target.measurableSet.diff
        ((e i).continuousOn_symm.isOpen_inter_preimage (e i).open_target hd.isOpen_compl).measurableSet
    refine le_trans (setIntegral_mono_on
      (((H.weighted_integrable hf i).mono_set inter_subset_left).norm)
      (ht.finite i).integrableOn hz (fun z hz => H.local_norm Q hs hb i z hz.1 hz.2)) ?_
    exact setIntegral_le_integral (ht.finite i) (ae_of_all _ (ht.nonneg i))
  have hh : Summable (variation e u b D) := ht.series.of_norm_bounded fun i => by
    rw [Real.norm_of_nonneg (variation_nonneg _ _ _ _ _)]
    exact he i
  refine ⟨hh, (hh.tsum_le_tsum he ht.series).trans ?_⟩
  simp_rw [integral_const_mul, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hv hc

end Weights

end ANNS.ChapterIII.RegularIntegration

