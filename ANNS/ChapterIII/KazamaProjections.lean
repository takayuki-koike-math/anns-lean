module

public import ANNS.ChapterIII.KazamaCauchy

/-! # ANNS III.2.199. Jointly holomorphic projections to the positive, negative and constant Laurent parts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}

theorem plus_hol (hf : Regular U r R F) (p : 0 < r) (h : r < R) :
    Inside U R (plus r R F) := by
  apply Hartogs.product (isOpen_ball.prod U.isOpen)
  · exact fun x hx => (inner_holomorphic p h (hol_slice hf hx.2)).differentiableAt
      (isOpen_ball.mem_nhds hx.1)
  intro x hx
  obtain ⟨j,k⟩ := radius_mem h hx.1
  exact (parameter hf j (p.trans j.1) k.ne x.2 hx.2).differentiableAt

theorem minus_hol (hf : Regular U r R F) (p : 0 < r) (h : r < R) :
    Inside U r⁻¹ (minus r R F) := by
  apply Hartogs.product (isOpen_ball.prod U.isOpen)
  · exact fun x hx => (outer_holomorphic p h (hol_slice hf hx.2)).differentiableAt
      (isOpen_ball.mem_nhds hx.1)
  rintro ⟨z,w⟩ ⟨hz,hw⟩
  change DifferentiableAt ℂ (fun y => outer r R (slice F y) z) w
  by_cases e : z = 0
  · simp only [e,outer_zero]
    exact differentiableAt_const _
  obtain ⟨j,k⟩ := inv_radius p h hz
  have n : ‖z⁻¹‖ ≠ (radius R⁻¹ r⁻¹ z)⁻¹ := by
    rw [norm_inv]
    exact ne_of_gt ((inv_lt_inv₀ ((norm_pos_iff.mpr e).trans k) (norm_pos_iff.mpr e)).mpr k)
  simp only [outer,exterior,ite_eq_right e]
  exact (parameter hf j (p.trans j.1) n w hw).differentiableAt.neg

theorem average_hol (hf : Regular U r R F) (p : 0 < r) (h : r < R) :
    AnalyticOnNhd ℂ (average r R F) U := by
  obtain ⟨s,l,j⟩ := exists_between h
  intro w hw
  apply (parameter hf ⟨l,j⟩ (p.trans l) (by rw [norm_zero];exact (p.trans l).ne) w hw).congr
  filter_upwards [U.isOpen.eventually_mem hw] with v hv
  exact (average_eq hf p h ⟨l,j⟩ hv).symm

def rest (r R : ℝ) (F : ℂ × ℂ → ℂ) (v : ℂ × ℂ) :=
  plus r R F v - average r R F v.2

theorem rest_hol (hf : Regular U r R F) (p : 0 < r) (h : r < R) :
    Inside U R (rest r R F) := by
  intro x hx
  exact (plus_hol hf p h x hx).sub ((average_hol hf p h x.2 hx.2).comp analyticAt_snd)

theorem rest_zero (r R : ℝ) (F : ℂ × ℂ → ℂ) (w : ℂ) : rest r R F (0,w) = 0 :=
  sub_self _

theorem minus_zero (r R : ℝ) (F : ℂ × ℂ → ℂ) (w : ℂ) : minus r R F (0,w) = 0 :=
  outer_zero _ _ _

theorem decompose (hf : Regular U r R F) (p : 0 < r) (h : r < R)
    (hz : z ∈ annulus r R) (hw : w ∈ U) :
    F (z,w) = rest r R F (z,w) + minus r R F (z⁻¹,w) + average r R F w := by
  have e : plus r R F (z,w) + minus r R F (z⁻¹,w) = F (z,w) :=
    AnnularCauchy.split p h (hol_slice hf hw) hz
  rw [← e,rest]
  abel

end ANNS.ChapterIII.Kazama.Suspension
