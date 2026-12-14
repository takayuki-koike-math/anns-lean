module

public import ANNS.ChapterI.GreenePointOrder
public import ANNS.ChapterI.GreenePointTest

/-! # A point-local functional vanishes on high powers of any coordinate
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

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open ContDiffMapSupportedIn
variable {n : ℕ} {D K : Compacts (Chart n)} {x v : Chart n} {i : Fin n}
    {T : SmoothSupported.Space D →L[ℝ] ℝ}
variable {U : Set (Chart n)} {f : Chart n → ℝ} {P : Divergence n}

theorem point_order_finite (hx : x ∈ interior (D : Set (Chart n)))
    (hl : ∀ b : SmoothSupported.Space D,RealGerm b x 0 → T b = 0) (i : Fin n) :
    ∃ k,PointOrder T x i k := by
  obtain ⟨m,hm⟩ := kills_of_zoom T
  refine ⟨m+1,?_⟩
  intro b f V ho hx' hf hb
  obtain ⟨d,hd⟩ := real_germ hx ho hx' hf
  let K : Compacts (Chart n) := ⟨Metric.closedBall 0 1,isCompact_closedBall _ _⟩
  have h0 : (0 : Chart n) ∈ interior (K : Set (Chart n)) :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos)
  have hg : ContDiff ℝ ∞ (fun y : Chart n ↦ (y i)^(m+1)) :=
    (ContinuousLinearMap.proj i : Chart n →L[ℝ] ℝ).contDiff.pow _
  obtain ⟨a,ha⟩ := test_germ h0 isOpen_univ (mem_univ _) hg.contDiffOn
  apply hm a d b x
  intro t _
  have ht : Tendsto (fun y ↦ t • (y-x)) (𝓝 x) (𝓝 (0 : Chart n)) := by
    have hh : ContinuousAt (fun y ↦ t • (y-x)) x := by fun_prop
    simpa using hh.tendsto
  have hz := ha.comp_tendsto ht
  have he : RealGerm (zoomProduct a d x t - (t^(m+1)) • b) x 0 := by
    unfold RealGerm at *
    filter_upwards [hz,hd,hb] with y hay hdy hby
    change (a (t • (y-x)) * d y - (t^(m+1)) • b y).re = 0
    change a (t • (y-x)) = (((t • (y-x)) i ^ (m+1) : ℝ) : ℂ) at hay
    rw [hay,Complex.real_smul,Complex.sub_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,hdy,hby]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,affine,mul_pow]
    ring
  simpa only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] using hl _ he

end ANNS.GreeneWu
