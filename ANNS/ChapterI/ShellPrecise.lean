module

public import ANNS.ChapterI.ShellAE

/-! # An upper semicontinuous representative built without choosing an exhaustion
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology ContDiff Laplacian
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

namespace Radial
variable {a d t : ℝ}

open TopologicalSpace
variable {Ω : Opens ℂ}

def scales (U : Set ℂ) (v : ℂ → ℝ) (z : ℂ) : Set (WithBot ℝ) :=
  {t | ∃ a : ℝ,0 < a ∧ disk a z ⊆ U ∧ t = (mean a v z : WithBot ℝ)}

def precise (U : Set ℂ) (v : ℂ → ℝ) (z : ℂ) := sInf (scales U v z)

theorem precise_le (v : ℂ → ℝ) (ha : 0 < a) (hs : disk a z ⊆ U) :
    precise U v z ≤ (mean a v z : WithBot ℝ) :=
  csInf_le (OrderBot.bddBelow _) ⟨a,ha,hs,rfl⟩

theorem scales_ne (h : U ∈ 𝓝 z) (v : ℂ → ℝ) : (scales U v z).Nonempty := by
  obtain ⟨a,ha,hs⟩ := (shell_nhds h).exists
  exact ⟨_,a,ha,hs,rfl⟩

theorem precise_upper (hv : LocallyIntegrableOn v Ω) (hp : SemiPositive Ω v) :
    UpperSemicontinuousOn (precise Ω v) Ω := by
  intro z hz t ht
  obtain ⟨y,⟨d,hd,hs,rfl⟩,hlt⟩ := (csInf_lt_iff (OrderBot.bddBelow _)
    (scales_ne (Ω.isOpen.mem_nhds hz) v)).mp ht
  have ha := half_pos hd
  have h := half_lt_self hd
  have e := (WithBot.coe_le_coe.mpr (mean_mono hv hp ha h.le hs)).trans_lt hlt
  obtain ⟨s,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt e)
  have he := (local_cont hv ha h hs).eventually (gt_mem_nhds (WithBot.coe_lt_coe.mp e))
  filter_upwards [(halo ha h z).filter_mono nhdsWithin_le_nhds,
    he.filter_mono nhdsWithin_le_nhds] with x hx hx'
  exact (precise_le v ha (hx.trans hs)).trans_lt (WithBot.coe_lt_coe.mpr hx')

theorem precise_ae (hv : LocallyIntegrableOn v Ω) (hp : SemiPositive Ω v) :
    precise Ω v =ᵐ[volume.restrict Ω] fun x ↦ (v x : WithBot ℝ) := by
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,ae_local_mean Ω.isOpen hv] with x hx h
  have hn := Ω.isOpen.mem_nhds hx
  apply le_antisymm
  · by_contra! he
    obtain ⟨y,hy,hy'⟩ := exists_between he
    obtain ⟨b,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hy)
    obtain ⟨a,⟨ha,hs⟩,h'⟩ := ((shell_nhds hn).and (h.eventually
      (gt_mem_nhds (WithBot.coe_lt_coe.mp hy)))).exists
    exact hy'.not_ge ((precise_le v ha hs).trans (WithBot.coe_le_coe.mpr (le_of_lt h')))
  · apply le_csInf (scales_ne hn v)
    rintro y ⟨d,hd,hs,rfl⟩
    apply WithBot.coe_le_coe.mpr
    refine le_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
      with a ha he using mean_mono hv hp ha (le_of_lt he) hs

theorem clip_compact {K : Set ℂ} (hK : IsCompact K) (hu : UpperSemicontinuousOn u K)
    (b : ℝ) : IntegrableOn (clip b u) K := by
  rcases K.eq_empty_or_nonempty with rfl|hk
  · simp
  obtain ⟨M,hM⟩ := (upper_clip hu b).bddAbove_of_isCompact hK
  have h : ∀ x ∈ K,clip b u x ≤ M := fun x hx ↦ hM (mem_image_of_mem _ hx)
  refine IntegrableOn.of_bound hK.measure_lt_top ?_ (|b| + |M|) ?_
  · apply aestronglyMeasurable_of_tendsto_ae atTop (f := majorant K (clip b u))
      (fun n ↦ (majorant_continuous hk h n).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact majorant_limit (upper_clip hu b) h hx
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact abs_bound (floor_le _ _ _) (h x hx)

theorem mean_lower (hv : LocallyIntegrableOn v Ω) (hp : SemiPositive Ω v)
    (ha : 0 < a) (hs : disk a z ⊆ Ω) (b : ℝ) :
    clip b (precise Ω v) z ≤ mean a (clip b (precise Ω v)) z := by
  let g := clip b (precise Ω v)
  have hi : Integrable (fun x ↦ shell a z x * g x) := by
    have H : IntegrableOn g (disk a z) :=
      clip_compact (isCompact_closedBall _ _) ((precise_upper hv hp).mono hs) b
    simp_rw [mul_comm (shell a z _)]
    exact int_on_support (isCompact_closedBall _ _) H (shell_smooth _ _).continuous (shell_support ha z)
  rw [clip_le_iff]
  constructor
  · rw [mean,le_inv_mul_iff₀ pi_pos,← shell_mass ha z,← integral_mul_const]
    exact integral_mono ((shell_int ha z).mul_const _) hi (fun x ↦
      mul_le_mul_of_nonneg_left (floor_le _ _ _) (shell_nonneg ha z x))
  · apply (precise_le v ha hs).trans
    apply WithBot.coe_le_coe.mpr
    refine mul_le_mul_of_nonneg_left (integral_mono_ae (mean_int hv ha hs) hi ?_) (by positivity)
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp (precise_ae hv hp)] with x hx
    by_cases e : x ∈ disk a z
    · exact mul_le_mul_of_nonneg_left (WithBot.coe_le_coe.mp ((hx (hs e)).symm.le.trans
        (le_clip b _ x))) (shell_nonneg ha z x)
    simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (shell a z) from
      fun h ↦ e (shell_support ha z h))]

end Radial

end ANNS.OneVariable
