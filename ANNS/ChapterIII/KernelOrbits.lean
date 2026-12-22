module

public import ANNS.ChapterIII.PshSmoothed

/-! # ANNS III.2.82. A radial kernel averages circular means in the complex directions. -/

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

theorem avg_rotate (f : H n → ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    avg (fun v ↦ f (w • v)) = avg f := by
  have he := phase_ball volume hw (0:H n) 1 (fun v ↦ kernel v * f v)
  simp only [zero_add,kernel_phase hw] at he
  exact he

theorem phase_average (hs : 0 < s) {z : ℂ} (hz : ‖z‖ = s) (a : H n) (f : H n → ℝ) :
    avg (fun v ↦ f (line a v z)) = smooth s f a := by
  let w : ℂ := (s:ℂ)⁻¹*z
  have hw : ‖w‖ = 1 := by
    simp only [w,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hs.le,hz,
      inv_mul_cancel₀ hs.ne']
  rw [smooth_avg hs, ← avg_rotate (fun v ↦ f (a+s • v)) hw]
  have he (v : H n) : s • (w • v) = z • v := by
    rw [← Complex.coe_smul,smul_smul,show (s:ℂ)*w = z from mul_inv_cancel_left₀
      (Complex.ofReal_ne_zero.mpr hs.ne') z]
  simp only [line,he]

theorem unit_slice {v : H n} (hv : v ∈ closedBall (0:H n) 1) (a : H n) (s : ℝ) :
    MapsTo (line a v) (closedBall 0 s) (closedBall a s) := by
  intro z hz
  rw [mem_closedBall_iff_norm,line,add_sub_cancel_left,norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hv)).trans
    (mem_closedBall_zero_iff.mp hz)

def orbit (u : H n → WithBot ℝ) (a : H n) (b s : ℝ) (v : H n) : ℝ :=
  circleAverage (cut b u ∘ line a v) 0 s

theorem orbit_formula (hu : UpperSemicontinuousOn u U) (hs : 0 < s)
    (h : closedBall a s ⊆ U) (b : ℝ) :
    finiteOnBall (orbit u a b s) ∧ avg (orbit u a b s) = smooth s (cut b u) a := by
  have hc : Continuous (uncurry (line a)) := by
    change Continuous (fun p : H n × ℂ ↦ a+p.2 • p.1)
    fun_prop
  obtain ⟨hi,he⟩ := avg_fubini (z := 0) hu hc hs.le
    (fun _ hv _ hz ↦ h (unit_slice hv a s hz)) b
  refine ⟨hi,he.trans ?_⟩
  have hh : EqOn (fun z ↦ avg (fun v ↦ cut b u (line a v z)))
      (fun _ ↦ smooth s (cut b u) a) (sphere 0 |s|) := by
    rw [abs_of_pos hs]
    exact fun _ hz ↦ phase_average hs (mem_sphere_zero_iff_norm.mp hz) a _
  rw [circleAverage_congr_sphere hh,circleAverage_const]

theorem orbit_const (u : H n → WithBot ℝ) (a : H n) (b s : ℝ) :
    orbit u a b s 0 = cut b u a := by
  rw [orbit, show cut b u ∘ line a (0:H n) = (fun _ ↦ cut b u a) by ext z; simp [line],
    circleAverage_const]

theorem center_le (hu : Psh U u) (hs : 0 < s) (h : closedBall a s ⊆ U) (b : ℝ) :
    cut b u a ≤ smooth s (cut b u) a := by
  obtain ⟨hi,he⟩ := orbit_formula hu.upper hs h b
  rw [← he,← avg_const n (cut b u a)]
  refine avg_le (finite_const _ _) hi ?_
  intro v hv
  by_cases h₀ : v = 0
  · rw [h₀,orbit_const]
  have t := (hu.slice a v h₀).circle hs (fun _ hz ↦ h (unit_slice hv a s hz)) b
  change cut b u (line a v 0) ≤ orbit u a b s v at t
  rwa [line_zero] at t

end ANNS.ChapterIII.Plurisubharmonic.Mollifier
