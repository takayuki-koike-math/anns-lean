module

public import ANNS.ChapterIII.ProjectionDiskCompact

/-! # ANNS III.2.90. Analytic sheets away from the exceptional locus provide the punctured lifting property. No choice of a global branch is made. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Maximum

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent ComplexGeometry

variable {n m : ℕ} {U : Set (H n)} {f : H n → WithBot ℝ} {G : H n → ℝ}
    {D : Set ℂ} {z : ℂ} {ε r : ℝ} {γ : ℂ → H n}

open Parametrization Oka.FiniteMap

variable {Z : Set (H n)} {π₀ : H n → H m} {W : Set (H m)}
    {d : H m → ℂ} {b : ℂ → H m} {q : ℕ}

theorem incidence_family (P : Parametrized π₀ Z W d q)
    (h0 : b 0 = 0) (hb : ∀ z,AnalyticAt ℂ b z) (hm : ∀ z,‖z‖ ≤ 1 → b z ∈ W)
    (hd : ∀ z,‖z‖ ≤ 1 → z ≠ 0 → d (b z) ≠ 0) :
    DiskFamily (incidence π₀ Z b) where
  compact := incidence_compact P.data (continuous_iff_continuousAt.mpr
    fun z ↦ (hb z).continuousAt) hm
  bound _ hp := hp.1
  onto := by
    intro z hz
    obtain ⟨y,hy,he⟩ := P.data.onto (hm z hz)
    exact ⟨y,hz,hy,he⟩
  central := by
    intro y hy
    have h : y ∈ Points π₀ Z 0 := ⟨hy.2.1,hy.2.2.trans h0⟩
    rwa [P.central,mem_singleton_iff] at h
  lift := by
    rintro ⟨z,y⟩ ⟨hz,hy,he⟩ hn hi
    change π₀ y = b z at he
    obtain ⟨_,s,hs,hsy,hg,_⟩ := P.data.sheet (b z) ⟨hm _ hz,hd _ hz hn⟩ y ⟨hy,he⟩
    rw [he] at hs hsy hg
    refine ⟨s ∘ b,hs.comp (hb z),hsy,?_⟩
    filter_upwards [(hb z).continuousAt.eventually hg,continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖z‖ < 1 from hi))] with t ht ht'
    exact ⟨ht'.le,ht⟩

theorem disk_family (P : Parametrized π₀ Z W d q)
    (hw : W ∈ 𝓝 0) (ha : AnalyticAt ℂ d 0) (hd : ∃ᶠ y in 𝓝 0,d y ≠ 0) :
    ∃ K : Set (ℂ × H n), DiskFamily K ∧ MapsTo Prod.snd K Z ∧
      MapsTo Prod.snd (boundary K) (overSet π₀ Z (away W d)) := by
  obtain ⟨b,h0,hb,hm,he⟩ := regular_disk hw ha hd
  refine ⟨_,incidence_family P h0 hb hm he,fun _ h ↦ h.2.1,?_⟩
  rintro ⟨z,y⟩ ⟨⟨hz,hy,hy'⟩,hu⟩
  have hn : z ≠ 0 := norm_ne_zero_iff.mp ((show ‖z‖ = 1 from hu).trans_ne one_ne_zero)
  refine ⟨hy,?_⟩
  change π₀ y = b z at hy'
  change π₀ y ∈ away W d
  rw [hy']
  exact ⟨hm z hz,he z hz hn⟩

end ANNS.ChapterIII.Plurisubharmonic.Maximum
