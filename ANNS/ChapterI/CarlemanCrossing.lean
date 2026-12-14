module

public import ANNS.ChapterI.CarlemanLevelShift

/-! # Propagation across a strictly separating noncritical level

Only smoothness and the coupled differential inequality near the point are needed for the unknown.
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

namespace ANNS.Carleman
open Metric

variable {n : ℕ} {a : Mat n} {u v φ : Scalar n} {Y Z : Vec n} {x : X n}
variable {ι : Type*} [Fintype ι] {f : ι → Scalar n} {K H B s τ : ℝ}

theorem cross (ha : Regular a) (hpos : Positive a x)
    (hu : ContDiff ℝ ∞ u) (hx : u x = 0) (hdu : dx u x ≠ 0)
    (hk : 0 ≤ K) (hf : ∀ᶠ y in 𝓝 x,∀ j,ContDiffAt ℝ ∞ (f j) y)
    (hi : ∀ᶠ y in 𝓝 x,Inequality a f K y)
    (hs : ∀ᶠ y in 𝓝 x,¬ ZeroNear f y → y ≠ x → u y < 0) :
    ZeroNear f x := by
  obtain ⟨c,H,_,hco⟩ := convexify ha hpos hu hx hdu
  let φ := bend c u
  have hp : ContDiff ℝ ∞ φ := bend_smooth c hu
  obtain ⟨B,hB,hG⟩ := good_near ha hp H hco
  have he : ∀ᶠ y in 𝓝 x,-1 < c * u y :=
    (continuous_const.mul hu.continuous).continuousAt.eventually (lt_mem_nhds (by simp [hx]))
  obtain ⟨R,hR,hr⟩ := nhds_basis_closedBall.mem_iff.mp
    (hG.and (hf.and (hi.and (hs.and he))))
  let b : ContDiffBump x := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  have hb : ContDiff ℝ ∞ (b : Scalar n) := b.contDiff
  have hc : tsupport (b : Scalar n) = closedBall x R := b.tsupport_eq
  let g := fun j ↦ (b : Scalar n)*f j
  have hg (j) : ContDiff ℝ ∞ (g j) :=
    cut_smooth _ hb (fun y hy ↦ (hr (hc ▸ hy)).2.1 j)
  obtain ⟨s,hsp,hsl⟩ := level_shift (x := x) (f := f) (R := R) hp.continuous (half_pos hR)
    (fun y hy h₀ hne ↦ bend_negative ((hr hy).2.2.2.1 h₀ hne) (hr hy).2.2.2.2)
  have hv : ∀ y,0 < φ y + s → ∀ j,g j y = 0 := by
    apply vanish_positive (H := H) ha hp hg (fun _ ↦ b.hasCompactSupport.mul_right) hB hk
    intro y
    by_cases hy : y ∈ closedBall x R
    · by_cases h₀ : ZeroNear f y
      · exact .inl (fun j ↦ cut_zero (.inr (h₀.mono (fun _ h ↦ h j))))
      · refine .inr ⟨(hr hy).1,fun h ↦ inequality_congr (hr hy).2.2.1
          (fun _ _ ↦ .rfl) (fun j ↦ cut_congr (b.eventuallyEq_one_of_mem_ball (hsl y hy h₀ h)) _)⟩
    · rw [← hc] at hy
      exact .inl (fun _ ↦ cut_zero (.inl (notMem_tsupport_iff_eventuallyEq.mp hy)))
  have he' : 0 < φ x + s := by simp [φ,bend,hx,hsp]
  filter_upwards [(hp.continuous.add continuous_const).continuousAt.eventually (lt_mem_nhds he'),
    b.eventuallyEq_one] with y hy hy' j
  simpa [g,hy'] using hv y hy j

end ANNS.Carleman
