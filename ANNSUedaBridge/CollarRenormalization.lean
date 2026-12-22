module

public import ANNSUedaBridge.CollarRestored

/-! # ANNS III.3.12. A full step in the logarithmic radius inequality. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}
variable {Y : ℝ} {Q : ℂ → ℂ}


/-- The same radius for every normalized map at the next angle. -/
def nextRadius (η A r : ℝ) := opening η (height A r)/(16 * Real.exp (2*A))

theorem nextRadius_pos (p : ScaleOK η) (A r : ℝ) : 0 < nextRadius η A r :=
  div_pos (opening_pos p _) (by positivity)

theorem ScaleRange.next_le (h : ScaleRange A r) (p : ScaleOK η) :
    nextRadius η A r ≤ opening η (height A r) := by
  apply div_le_self (opening_pos p _).le
  linarith [Real.one_le_exp (show 0 ≤ 2*A by linarith [h.long])]

theorem ScaleRange.next_small (h : ScaleRange A r) (p : ScaleOK η) :
    nextRadius η A r ≤ 1 := by
  refine (h.next_le p).trans ?_
  have hy : 0 ≤ height A r := by linarith [h.height_ge]
  exact (mul_le_of_le_one_right p.pos.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans p.le

theorem Bridge.restored_chart (d : Bridge η A r G F J H) :
    InverseChart (rot A) (nextRadius η A r) G (restored η A J H) := by
  have p := d.data.size
  have h := d.scale.next_le p
  refine ⟨fun z hz => analyticAt_id.mul (d.reduced_reg _ (ball_subset_ball h hz)),
    by simp [restored],d.restored_first,fun z hz => ?_,d.restored_equation⟩
  rw [d.restored_slope,← d.reduced_zero]
  have t := opening_pos p (height A r)
  refine (schwarz_delta d.reduced_reg d.reduced_norm (hz.trans_le h)).trans ?_
  calc
    _ ≤ 2*Real.exp (2*A)/opening η (height A r) * nextRadius η A r := by gcongr
    _ = 1/8 := by unfold nextRadius;field_simp;ring

theorem renormalize (p : ScaleOK η)
    (m : ∀ A : ℝ, 1 ≤ A → ∀ G : ℂ → ℂ, BoundedGerm (rot A) G →
      ∃ F J, Realizes η A G F J)
    (hA : 1 < A) (d : Good (rot (-1/A : ℝ)) r) :
    Good (rot A) (nextRadius η A r) := by
  have s : ScaleRange A r := ⟨hA.le,d.pos,d.small,d.scaled hA⟩
  refine ⟨nextRadius_pos p _ _,s.next_small p,fun G g => ?_⟩
  obtain ⟨F,J,e⟩ := m A hA.le G g
  obtain ⟨H,h⟩ := d.chart _ (e.collar.parent_class e.period)
  exact ⟨_,(show Bridge η A r G F J H from ⟨e,s,h⟩).restored_chart⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
