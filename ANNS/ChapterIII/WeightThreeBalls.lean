module

public import ANNS.ChapterIII.WeightAnnulus

/-! # ANNS III.2.113. Logarithmic barriers and the change of scale of a plurisubharmonic weight. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open TopologicalSpace
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic LelongNumber
open Real InnerProductSpace MeasureTheory Metric

variable {b c r R M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E → WithBot ℝ} {D : Set E} {x y z : E} {A : ℝ}

/-- A version of the three-balls inequality with no supremum convention at poles. -/
theorem three_balls (ho : IsOpen D) (hu : Psh D u) (hr : 0 < r)
    (hs : closedBall x R ⊆ D)
    (hi : ∀ w ∈ closedBall x r, u w ≤ (↑(c * log (r^2) + b) : WithBot ℝ))
    (he : ∀ w ∈ closedBall x R, u w ≤ (↑(c * log (R^2) + b) : WithBot ℝ))
    (hy : r ≤ ‖y-x‖) (hy' : ‖y-x‖ ≤ R) :
    u y ≤ (↑(c * log (‖y-x‖^2) + b) : WithBot ℝ) := by
  have hd := hr.trans_le hy
  have hR := hd.trans_le hy'
  have hL : closedBall (0:ℂ) (R / ‖y-x‖) ⊆ line x (y-x) ⁻¹' D := by
    intro w hw
    apply hs
    rw [mem_closedBall_iff_norm,line_distance]
    exact (le_div_iff₀ hd).mp (by simpa using mem_closedBall_iff_norm.mp hw)
  have aux {s : ℝ} (h : 0 < s)
      (hw : ∀ w ∈ closedBall x s, u w ≤ (↑(c * log (s^2) + b) : WithBot ℝ))
      (w : ℂ) (hw' : w ∈ sphere (0:ℂ) (s / ‖y-x‖)) :
      (u ∘ line x (y-x)) w ≤
      (↑(c * log ((s / ‖y-x‖)^2) + (c * log (‖y-x‖^2) + b)) : WithBot ℝ) := by
    rw [div_pow,log_div (pow_ne_zero _ h.ne') (pow_ne_zero _ hd.ne'),
      show c * (log (s^2) - log (‖y-x‖^2)) + (c * log (‖y-x‖^2) + b) =
        c * log (s^2) + b by ring]
    apply hw
    rw [mem_closedBall_iff_norm,line_distance]
    exact (le_div_iff₀ hd).mp (by simpa using (mem_sphere_iff_norm.mp hw').le)
  have h := disk_annulus (ho.preimage (line_cont x (y-x)))
    (hu.slice x (y-x) (norm_pos_iff.mp hd)) (div_pos hr hd)
    ((div_le_one hd).mpr hy) ((one_le_div hd).mpr hy') hL (aux hr hi) (aux hR he)
  simpa only [Function.comp_apply,line,one_smul,add_sub_cancel] using h

theorem rise_limit {s t A : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (ht : 0 < t)
    (h : s ≤ A * t) :
    c * log (s^2) ≤ c * log (A^2) + c * log (t^2) := by
  have ha : 0 < A := pos_of_mul_pos_left (hs.trans_le h) ht.le
  rw [← mul_add, ← log_mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ ht.ne'), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (log_le_log (sq_pos_of_pos hs)
    (pow_le_pow_left₀ hs.le h 2)) hc

/-- One fixed finite value controls all the slopes. -/
theorem intercept_bound (ho : IsOpen D) (hu : Psh D u) (hw : Window D u x R M)
    (hc : 0 ≤ c) (hz : z ∈ closedBall x (R/2))
    (hz' : (↑(M - c * log (2^2)) : WithBot ℝ) < u z)
    (hr : 0 < r) (hs : r ≤ R/2)
    (hi : ∀ w ∈ closedBall x r, u w ≤ (b : WithBot ℝ)) :
    M ≤ c * log (R^2) + (b - c * log (r^2)) := by
  by_contra! h
  let a := M - c * log (R^2)
  have h' : b ≤ c * log (r^2) + a := by unfold a; linarith
  have H (w) (h : w ∈ closedBall x r) : u w ≤ (↑(c * log (r^2) + a) : WithBot ℝ) :=
    (hi w h).trans (WithBot.coe_le_coe.mpr h')
  have J (w) (h : w ∈ closedBall x R) : u w ≤ (↑(c * log (R^2) + a) : WithBot ℝ) :=
    (hw.bounded _ h).trans (WithBot.coe_le_coe.mpr (by unfold a; linarith))
  have aux {t : ℝ} (ht : 0 < t) (ht' : t ≤ R/2) :
      c * log (t^2) + a ≤ M - c * log (2^2) := by
    have ha : log (R^2) = log (2^2) + log ((R/2)^2) := by
      rw [← log_mul (by norm_num) (pow_ne_zero _ (half_pos hw.radius).ne'), ← mul_pow,
        mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    have hle := mul_le_mul_of_nonneg_left
      (log_le_log (sq_pos_of_pos ht) (pow_le_pow_left₀ ht.le ht' 2)) hc
    unfold a
    rw [ha]
    linarith
  apply hz'.not_ge
  have hzy := mem_closedBall_iff_norm.mp hz
  rcases le_total ‖z-x‖ r with he|he
  · exact (H z (mem_closedBall_iff_norm.mpr he)).trans (WithBot.coe_le_coe.mpr (aux hr hs))
  exact (three_balls ho hu hr hw.inside H J he (by linarith)).trans
    (WithBot.coe_le_coe.mpr (aux (hr.trans_le he) hzy))

theorem local_growth (ho : IsOpen D) (hu : Psh D u) (hw : Window D u x R M)
    (hc : 0 ≤ c) (hz : z ∈ closedBall x (R/2))
    (hz' : (↑(M - c * log (2^2)) : WithBot ℝ) < u z)
    (hr : 0 < r) (hs : r ≤ R/2)
    (hi : ∀ w ∈ closedBall x r, u w ≤ (b : WithBot ℝ))
    (ha : 1 ≤ A) (ht : A * r ≤ R) (hy : y ∈ closedBall x (A*r)) :
    u y ≤ (↑(b + c * log (A^2)) : WithBot ℝ) := by
  rcases le_total ‖y-x‖ r with he|he
  · exact (hi y (mem_closedBall_iff_norm.mpr he)).trans
      (WithBot.coe_le_coe.mpr (le_add_of_nonneg_right
        (mul_nonneg hc (log_nonneg (one_le_pow₀ ha)))))
  have hb := intercept_bound ho hu hw hc hz hz' hr hs hi
  have hi' (w) (h : w ∈ closedBall x r) :
      u w ≤ (↑(c * log (r^2) + (b-c*log (r^2))) : WithBot ℝ) :=
    (hi _ h).trans (WithBot.coe_le_coe.mpr (by linarith))
  have hy' := mem_closedBall_iff_norm.mp hy
  refine (three_balls ho hu hr hw.inside hi'
    (fun w h => (hw.bounded w h).trans (WithBot.coe_le_coe.mpr hb)) he
    (hy'.trans ht)).trans (WithBot.coe_le_coe.mpr ?_)
  linarith [rise_limit hc (hr.trans_le he) hr hy']

end ANNS.ChapterIII.MetricRegularization
