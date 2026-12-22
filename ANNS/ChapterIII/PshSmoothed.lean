module

public import ANNS.ChapterIII.KernelRoom

/-! # ANNS III.2.82. The submean inequality for convolutions of affine slices. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Mollifier

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent Function TopologicalSpace
open scoped ENNReal Convolution

variable {n : ℕ} {U V : Set (H n)} {x y a : H n} {r s t : ℝ} {f g : H n → ℝ} {u : H n → WithBot ℝ}

theorem shifted_slice (a v w : H n) (s : ℝ) (z : ℂ) :
    line (a+s • v) w z = line a w z+s • v := add_right_comm _ _ _

theorem smooth_submean (hu : Psh U u) (h : Room V s U) (hs : 0 < s) (b : ℝ)
    {z : ℂ} {w : H n} (hw : w ≠ 0) (hr : 0 < r) (hd : MapsTo (line a w) (closedBall z r) V) :
    smooth s (cut b u) (line a w z) ≤ circleAverage (smooth s (cut b u) ∘ line a w) z r := by
  let F := fun v : H n ↦ line (a+s • v) w
  have hc : Continuous (uncurry F) := by
    change Continuous (fun p : H n × ℂ ↦ (a+s • p.1)+p.2 • w)
    fun_prop
  have hm (v) (hv : v ∈ closedBall (0:H n) 1) : MapsTo (F v) (closedBall z r) U := by
    intro ζ hζ
    rw [show F v ζ = _ from shifted_slice a v w s ζ]
    exact h.shift hs.le (hd hζ) hv
  obtain ⟨hf,he⟩ := avg_fubini hu.upper hc hr.le hm b
  rw [smooth_avg hs]
  apply (avg_le (finite_shift hu.upper hs.le (h _ (hd (mem_closedBall_self hr.le))) b) hf ?_).trans_eq
  · rw [he]
    apply congrArg (fun f ↦ circleAverage f z r)
    funext ζ
    simp only [F,shifted_slice,comp_apply,smooth_avg hs]
  intro v hv
  rw [← shifted_slice]
  exact (hu.slice (a+s • v) w hw).circle hr (hm v hv) b

theorem smooth_psh (hu : Psh U u) (ho : IsOpen V) (h : Room V s U) (hs : 0 < s)
    (b : ℝ) (hc : ContinuousOn (smooth s (cut b u)) V) :
    Psh V (Plane.ofReal (smooth s (cut b u))) := by
  refine ⟨Plane.upper_iff.mpr hc.upperSemicontinuousOn,fun a w hw ↦ ?_⟩
  have hop := ho.preimage (line_cont a w)
  apply Plane.of_mean hop (hc.comp (line_cont a w).continuousOn (mapsTo_preimage _ _))
  intro z hz
  filter_upwards [small_discs (hop.mem_nhds hz)] with r hr using
    smooth_submean hu h hs b hw hr.1 hr.2

theorem smooth_cut (hu : Psh U u) (ho : IsOpen V) (hk : IsCompact U)
    (h : Room V s U) (hs : 0 < s) (b : ℝ) :
    ContDiffOn ℝ ∞ (smooth s (cut b u)) V ∧ Psh V (Plane.ofReal (smooth s (cut b u))) := by
  have hc := contDiff_room h hk.measurableSet hs
    (cut_integrable hk hu.upper (Subset.rfl) hk.measurableSet hk.measure_lt_top b)
  exact ⟨hc,smooth_psh hu ho h hs b hc.continuousOn⟩

end ANNS.ChapterIII.Plurisubharmonic.Mollifier
