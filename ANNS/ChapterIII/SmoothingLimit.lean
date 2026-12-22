module

public import ANNS.ChapterIII.PshRepresentative

/-! # ANNS III.2.82. The decreasing limit is a representative by differentiation of the original L¹ class. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

open Positivity OneOne Levi Hypersurface Jet MeasureCoefficients TensorProduct Complex
open scoped TensorProduct

variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℝ} {x v : H n}

open Mollifier
open scoped Convolution
variable {s t r : ℝ} {g : H n → ℝ} {u : H n → WithBot ℝ} {V U : Set (H n)}

theorem inf_tendsto_real {a : ℕ → ℝ} {b : ℝ} (ha : Antitone a) (hb : Tendsto a atTop (𝓝 b)) :
    (⨅ j, (a j : WithBot ℝ)) = b := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt h)
    have hc' : c ≤ b := ge_of_tendsto hb (Eventually.of_forall fun i ↦ WithBot.coe_le_coe.mp
      (hc.le.trans (ciInf_le (OrderBot.bddBelow _) i)))
    rw [← hc] at h
    exact (WithBot.coe_lt_coe.mp h).not_ge hc'
  refine le_ciInf fun j ↦ WithBot.coe_le_coe.mpr (le_of_tendsto hb ?_)
  exact (eventually_ge_atTop j).mono (fun _ h ↦ ha h)

def upperLimit (r : ℝ) (g : H n → ℝ) (x : H n) : WithBot ℝ :=
  ⨅ j,Plane.ofReal (smooth (radius r j) g) x

theorem decreasing_rep (hg : LocallyIntegrable g volume) (ho : IsOpen V) (hr : 0 < r)
    (hp : ∀ s : ℝ, 0 < s → s ≤ r → Psh V (Plane.ofReal (smooth s g)))
    (hm : ∀ x ∈ V,∀ s t : ℝ, 0 < s → s ≤ t → t ≤ r → smooth s g x ≤ smooth t g x)
    (he : EqOn g f V) :
    RepOn V f (upperLimit r g) := by
  have hd (x) (hx : x ∈ V) : Antitone (fun j ↦ smooth (radius r j) g x) :=
    fun _ _ h ↦ hm x hx _ _ (radius_pos hr _) (radius_anti hr.le h) (radius_le hr.le _)
  refine ⟨decreasing ho (fun j ↦ hp _ (radius_pos hr j) (radius_le hr.le j))
    (fun x hx _ _ h ↦ WithBot.coe_le_coe.mpr (hd x hx h)),?_⟩
  filter_upwards [ae_restrict_of_ae (tendsto_ae hg),ae_restrict_mem ho.measurableSet] with x hx hx'
  exact (inf_tendsto_real (hd x hx') (hx.comp (radius_tendsto hr))).trans
    (congrArg (fun c : ℝ ↦ (c:WithBot ℝ)) (he hx'))

theorem nested (a : H n) (ht : t+s ≤ r) : Room (ball a t) s (ball a r) := by
  intro x hx y hy
  exact mem_ball.mpr ((dist_triangle y x a).trans_lt (by
    linarith [mem_ball.mp hx,mem_closedBall.mp hy]))

theorem local_data (hf : LocallyIntegrableOn f Ω volume) (hp : nonnegativeTrace Ω f)
    (hx : x ∈ Ω) :
    ∃ r : ℝ,0 < r ∧ ball x r ⊆ Ω ∧ ∃ g, LocallyIntegrable g volume ∧ EqOn g f (ball x r) ∧
      ∀ s : ℝ, 0 < s → s ≤ r → Psh (ball x (2*r)) (Plane.ofReal (smooth s g)) := by
  obtain ⟨t,ht,hsub⟩ := small_balls (Ω.isOpen.mem_nhds hx)
  have hk := isCompact_closedBall x t
  have hr := show 0 < t/3 by linarith
  have hi := ((integrable_indicator_iff hk.measurableSet).mpr
    (hf.integrableOn_compact_subset hsub hk)).locallyIntegrable
  have hs : ball x (t/3) ⊆ closedBall x t :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  refine ⟨_,hr,hs.trans hsub,_,hi,fun _ hy ↦ indicator_of_mem (hs hy) _,?_⟩
  intro s h₀ h
  exact psh_smoothed_on hi hp h₀ isOpen_ball (room_ball x (by linarith)) hsub
    (fun _ hy ↦ indicator_of_mem hy _)

end ANNS.ChapterIII.Plurisubharmonic.Representation
