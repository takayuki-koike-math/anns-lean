module

public import ANNS.ChapterIII.SiuMovingPeak

/-! # ANNS III.2.103. A plurisubharmonic envelope with no regularization in the auxiliary variables. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SiuLevels

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic LelongNumber
open ANNS.ChapterIII.MetricRegularization
open Real InnerProductSpace MeasureTheory Metric

variable {b c r R M : ℝ}
open ComplexTangent ComplexGeometry ComplexGeometry.Slice
open scoped ENNReal
variable {n k : ℕ} {U : Set (H n)} {x y z : H n} {v : H (n+k)}
    {u : H n → WithBot ℝ} {d t : ℝ}

theorem pull_linear {m : ℕ} (hu : Psh U u) (L : H m →L[ℂ] H n) :
    Psh (L ⁻¹' U) (u ∘ L) := by
  refine ⟨hu.upper.comp L.continuous.continuousOn (fun _ h => h),?_⟩
  intro a b _
  have he : L ∘ line a b = line (L a) (L b) := by
    ext z i
    simp [line]
  rw [Function.comp_assoc,← Set.preimage_comp,he]
  by_cases h : L b = 0
  · rw [h]
    have hh : u ∘ line (L a) 0 = fun _ => u (L a) := by ext; simp [line]
    rw [hh]
    exact (Plurisubharmonic.constant univ (u (L a))).slice (0:ℂ) 1 one_ne_zero |>.mono
      (subset_univ _)
  exact hu.slice _ _ h

/-- The touching minorant is obtained by evaluating u at a single complex
linear selection. This works on the whole tube even at a pole of u. -/
theorem peak_psh [NeZero k] (ho : IsOpen U) (hu : Psh U u) :
    Psh (domain k U) (peak u k) := by
  apply of_slice_support (domain_open ho) (peak_upper ho hu)
  intro w hw a _
  obtain ⟨y,hy,he⟩ := (peak_spec hu hw).1
  obtain ⟨i,b,hb,rfl⟩ := step_exists hy
  refine ⟨domain k U,domain_open ho,hw,u ∘ step i b,
    (pull_linear hu _).mono (fun v hv => hv (step_mem i hb v)),he,?_⟩
  intro z hz
  exact (peak_spec hu hz).2 _ (step_mem i hb _)

theorem peak_zero (hu : Psh U u) (hx : x ∈ U) (k : ℕ) :
    peak u k (incl n k x) = u x := by
  obtain ⟨y,hy,he⟩ := (peak_spec hu (incl_domain.mpr hx : incl n k x ∈ domain k U)).1
  have h : y = x := by simpa [fiber] using hy
  exact he.symm.trans (congrArg u h)

theorem peak_upper_barrier [NeZero n] [NeZero k] (ho : IsOpen U) (hu : Psh U u) (hx : x ∈ U)
    (h : Valid u x) (hp : 0 < c) (hc : c ≤ number u x) :
    ∃ B δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ v ∈ closedBall (incl n k x) r,
      peak u k v ≤ (↑(c * log (r^2) + B) : WithBot ℝ) := by
  obtain ⟨B,δ,hδ,hb⟩ := upper_barrier h hp hc
  obtain ⟨ε,hε,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    ((domain_open ho).mem_nhds (incl_domain.mpr hx : incl n k x ∈ domain k U))
  refine ⟨c * log (2^2) + B,min (δ/2) ε,lt_min (half_pos hδ) hε,?_⟩
  intro r hr hr' v hv
  obtain ⟨y,hy,he⟩ := (peak_spec hu (hs (closedBall_subset_closedBall
    (hr'.trans (min_le_right _ _)) hv))).1
  rw [← he]
  have h₁ := hr'.trans (min_le_left _ _)
  have h₂ := hb (2*r) (by positivity) (by linarith) y (fiber_near hv hy)
  rw [mul_pow,log_mul (by norm_num) (by positivity)] at h₂
  exact h₂.trans_eq (congrArg (fun t : ℝ ↦ (t : WithBot ℝ)) (by ring))

theorem peak_lower_barrier [NeZero n] [NeZero k] (ho : IsOpen U) (hu : Psh U u) (hx : x ∈ U)
    (h : Valid u x) (hc : number u x < c) :
    ∃ B : ℝ, ∀ᶠ v in 𝓝 (incl n k x), last n k v ≠ 0 →
      (↑(c * log (‖last n k v‖^2) + B) : WithBot ℝ) < peak u k v := by
  obtain ⟨B,δ,hδ,hb⟩ := lower_barrier h hc
  have he : Tendsto (first n k) (𝓝 (incl n k x)) (𝓝 x) := by
    simpa using (first n k).continuous.tendsto (incl n k x)
  have hr : ∀ᶠ v in 𝓝 (incl n k x), ‖last n k v‖ < δ :=
    (last n k).continuous.norm.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
  refine ⟨B,?_⟩
  filter_upwards [he.eventually hb,hr,(domain_open ho).mem_nhds
    (incl_domain.mpr hx : incl n k x ∈ domain k U)] with v hh hv hd
  intro hn
  obtain ⟨w,hw,hw'⟩ := hh _ (norm_pos_iff.mpr hn) hv.le
  exact hw'.trans_le ((peak_spec hu hd).2 w hw)

end ANNS.ChapterIII.SiuLevels
