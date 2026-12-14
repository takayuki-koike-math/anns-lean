module

public import ANNS.ChapterI.EllipticDifferenceSystem

/-! # From local differences to global compactly supported tests

Support may move at each step, but any fixed word is eventually carried in a single compact subset.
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
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

variable {n : ℕ} {K L U : Set (Chart n)} {F G : ℕ → Chart n → ℂ}

open scoped Pointwise in
theorem quotients_supported (hU : IsOpen U) (hs : K ⊆ U) (hK : IsCompact K)
    (hf : ∀ t,tsupport (F t) ⊆ K) (w : List (Fin n)) :
    ∃ L ⊆ U,IsCompact L ∧ ∀ᶠ t in atTop,∀ x ∉ L,quotients w F t x = 0 := by
  induction w with
  | nil =>
    exact ⟨K,hs,hK,Eventually.of_forall fun t x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hf t h)⟩
  | cons i w ih =>
    obtain ⟨L,hl,hL,he⟩ := ih
    obtain ⟨r,hr,hr'⟩ := hL.exists_cthickening_subset_open hU hl
    let S := Metric.cthickening r L
    refine ⟨S,hr',hL.cthickening,?_⟩
    filter_upwards [(stepVector_zero i).eventually (Metric.ball_mem_nhds _ hr),he] with t ht hz x hx
    have h₁ : x ∉ L := fun h ↦ hx (Metric.self_subset_cthickening L h)
    have h₂ : stepVector i t + x ∉ L := fun h ↦ hx
      (Metric.mem_cthickening_of_dist_le _ _ _ _ h (by
        rw [dist_comm,dist_eq_norm,add_sub_cancel_right]
        simpa using ht.le))
    simp only [quotients,delta,moves,hz _ h₁,hz _ h₂,sub_zero,mul_zero]

theorem localized_quotients (hU : IsOpen U) {c : Chart n → ℂ} (hc : ContDiff ℝ ∞ c)
    (hs : tsupport c ⊆ U) (hcs : HasCompactSupport c)
    (hv : ∀ z, LocallyNull U (quotients z F)) (w : List (Fin n)) :
    Vanishes univ (quotients w (fun t x ↦ c x * F t x)) := by
  obtain ⟨L,hl,hL,he⟩ := quotients_supported (F := fun t x ↦ c x * F t x)
    hU hs hcs (fun _ ↦ tsupport_mul_subset_left) w
  exact (quotients_mul_null (G := F) hU (regularFactor_of_smooth hc) w
    (fun z _ ↦ hv z) L hl hL).extend he

end ANNS.EllipticLocal
