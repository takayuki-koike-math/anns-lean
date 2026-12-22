module

public import ANNS.ChapterIII.ExtendedWeights
public import ANNS.ChapterIII.ExtendedWeightedError
public import ANNS.ChapterI.RiemannianSumError

/-! # ANNS III.2.107, generalizing I.8.63 (RiemannianGlobalSmooth). Smooth compactly supported approximation on a Riemannian manifold

Choose the tolerance after bounding the partition derivatives. At each point subtract the same scalar multiple of their sum, which vanishes on a neighborhood of the support.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ChapterIII.ExtendedCutoff
open Metric Manifold

universe u
open scoped Bundle
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {M : Type u} [EMetricSpace M] [ChartedSpace G M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "I" => 𝓘(ℝ,G)
variable [IsManifold 𝓘(ℝ,G) ∞ M] [IsContinuousRiemannianBundle G (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "F" => TangentSpace I
variable [IsRiemannianManifold 𝓘(ℝ,G) M]

variable [FiniteDimensional ℝ G]
variable {f : M → ℝ} {L ε : ℝ}

theorem smooth_compact [SigmaCompactSpace M] (hf : HasCompactSupport f) (hL : 0 < L)
    (hl : ∀ y z (r : ℝ),0 ≤ r → edist y z ≤ ENNReal.ofReal r → f y ≤ f z + L * r) (he : 0 < ε) :
    ∃ g : M → ℝ,ContMDiff I 𝓘(ℝ) ∞ g ∧ HasCompactSupport g ∧
      (∀ y ∈ tsupport f,|g y - f y| ≤ ε) ∧ ∀ y,‖grad (G := G) g y‖ ≤ 5*L := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace G M
  obtain ⟨K,hK,hfK⟩ := exists_compact_superset (show IsCompact (tsupport f) from hf)
  obtain ⟨P⟩ := weights (G := G) hK
  choose C hC hb using fun i ↦ weight_bound (P.smooth i) (P.compact i)
  let S := ∑ i,C i
  have hs : 0 ≤ S := Finset.sum_nonneg (fun i _ ↦ hC i)
  let d := min ε (L / (S+1))
  have hd : 0 < d := lt_min he (by positivity)
  have hds : d * S ≤ L :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le).trans
      ((le_div_iff₀ (by positivity : 0 < S+1)).mp (min_le_right _ _))
  have hloc (i : P.Index) : ∃ v : M → ℝ,∀ y ∈ tsupport (P.w i),
      ContMDiffAt I 𝓘(ℝ) ∞ v y ∧ |v y - f y| ≤ d ∧ ‖grad (G := G) v y‖ ≤ 4*L := by
    obtain ⟨x,U,hx,hU⟩ := P.charts i
    exact local_smoothing hx (P.compact i) hU hL hl hd
  choose v hv using hloc
  let a := fun i ↦ P.w i * v i
  have h (i : P.Index) (y : M) := weighted_error (P.smooth i) (P.nonneg i) (hv i) y
  have ha (i) (y) : ContMDiffAt I 𝓘(ℝ) ∞ (a i) y := (h i y).1
  refine ⟨∑ i,a i,?_,compact_sum _ a (fun i ↦ (P.compact i).mul_right),?_,?_⟩
  · rw [show (∑ i,a i) = fun z ↦ ∑ i,a i z by ext; simp]
    exact fun y ↦ ContMDiffAt.sum (fun i _ ↦ ha i y)
  · intro y hy
    rw [Finset.sum_apply]
    exact (RiemannianCutoff.value_error (fun i ↦ a i y) (fun i ↦ P.w i y) (f y) d
      (P.eq y (interior_subset (hfK hy))) (fun i ↦ (h i y).2.1)).trans (min_le_left _ _)
  · intro y
    have hm : f y • (∑ i,grad (G := G) (P.w i) y) = 0 := by
      by_cases hz : f y = 0
      · rw [hz,zero_smul]
      have hu : (∑ i,P.w i) =ᶠ[𝓝 y] fun _ ↦ 1 := by
        filter_upwards [mem_interior_iff_mem_nhds.mp (hfK (subset_tsupport f hz))] with z hz'
        rw [Finset.sum_apply]
        exact P.eq z hz'
      rw [← grad_sum _ P.w (fun i ↦ P.smooth i y),grad_congr hu,grad_const,smul_zero]
    rw [grad_sum _ a (fun i ↦ ha i y)]
    exact RiemannianCutoff.sum_error (fun i ↦ grad (G := G) (a i) y) (fun i ↦ grad (G := G) (P.w i) y)
      (fun i ↦ P.w i y) C (f y) L d (P.upper y) hL hd hds (fun i ↦ hb i y) hm
      (fun i ↦ (h i y).2.2)

end ANNS.ChapterIII.ExtendedCutoff
