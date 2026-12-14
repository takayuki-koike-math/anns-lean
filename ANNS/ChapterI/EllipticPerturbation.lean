module

public import ANNS.ChapterI.EllipticFrozenEstimate
public import ANNS.ChapterI.EllipticEnvelopes

/-! # Perturbing the principal system on a chart neighborhood

Variation is required only on the prescribed carrier K. The auxiliary L²
functions need only majorize the variable-coefficient system there.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev

variable {n r m : ℕ}

def Oscillation (A : Coefficients n r m) (x : Chart n) (K : Set (Chart n)) (δ : ℝ) : Prop :=
  ∀ y ∈ K, ∀ a z, ‖entry A x a z - entry A y a z‖ ≤ δ

theorem variation_pointwise {ι : Type*} [Fintype ι] (c d f : ι → ℂ)
    {δ : ℝ} (hc : ∀ i, ‖c i-d i‖ ≤ δ) :
    ‖∑ i,c i * f i‖ ≤ ‖∑ i,d i * f i‖ + δ * ∑ i, ‖f i‖ := by
  have h : (∑ i,c i * f i) = (∑ i,d i * f i) + ∑ i,(c i-d i) * f i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h]
  apply (norm_add_le _ _).trans
  apply add_le_add_right
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)))

def TopControlled (A : Coefficients n r m) (K : Set (Chart n)) (D : ℝ) : Prop :=
  ∀ (f : Fin r → Cut n) (g : Fin r → L2Chart n),
    (∀ b,tsupport (f b).val.val ⊆ K) →
    (∀ a,∀ᵐ y ∂volume,y ∈ K →
      ‖principal A (fun b ↦ (f b).val.val) a y‖ ≤ ‖g a y‖) →
    topNorm m f ≤ D * ∑ a, ‖g a‖

theorem variation_bound {A : Coefficients n r m} {x : Chart n} {K : Set (Chart n)}
    {δ : ℝ} (hδ : 0 ≤ δ) (ho : Oscillation A x K δ)
    (f : Fin r → Cut n) (a : Fin r) (g : L2Chart n)
    (hf : ∀ b, tsupport (f b).val.val ⊆ K)
    (hg : ∀ᵐ y ∂volume, y ∈ K →
      ‖principal A (fun b ↦ (f b).val.val) a y‖ ≤ ‖g y‖) :
    ‖frozen A x f a‖ ≤ ‖g‖ + δ * topNorm m f := by
  let d := fun (z : TopIndex n r m) ↦ jet z.1 (f z.2)
  apply l2_perturb_bound _ _ d hδ
  filter_upwards [frozen_ae A x f a,hg,
    sum_norm_representatives d (fun z ↦ jet_ae z.1 (f z.2))] with y hy hv hz
  rw [hy,hz]
  let F := fun z : TopIndex n r m ↦
    coordinatePartial (Pi.basisFun ℝ (Fin n)) z.1 (f z.2).val.val y
  by_cases h : y ∈ K
  · exact (variation_pointwise (entry A x a) (entry A y a) F
      (ho y h a)).trans (add_le_add_left (hv h) _)
  · have he (z : TopIndex n r m) : F z = 0 := by
      have ht := partial_tsupport_subset (Pi.basisFun ℝ (Fin n)) z.1 (f z.2)
      change partialLM (Pi.basisFun ℝ (Fin n)) z.1 (f z.2) y = 0
      exact image_eq_zero_of_notMem_tsupport fun hh ↦ h (hf z.2 (ht hh))
    change ‖∑ z, entry A x a z * F z‖ ≤ ‖g y‖ + δ * ∑ z, ‖F z‖
    simp [he]

end ANNS.EllipticLocal
