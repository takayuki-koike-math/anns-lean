module

public import ANNS.ChapterIII.DiskPerronValues

/-! # ANNS III.2.88. Patching a continuous function on an ambient ball into a competitor. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
open Plurisubharmonic.Envelope Poles
variable {f g : H n → WithBot ℝ} {d : H n → ℂ}
open Plurisubharmonic.Strict AnalyticGeometry.Exhaustion
open scoped ComplexConjugate

/-- Replace v inside an open set by its maximum with a second germ. -/
def patch (U : Set (H n)) (v w : H n → ℝ) (z : H n) : ℝ :=
  if z ∈ U then max (v z) (w z) else v z

theorem patch_germ (ho : IsOpen U) (hi : U ⊆ V) (hc : IsClosed V)
    (hv : CPS v x) (hw : x ∈ V → CPS u x) (hb : x ∈ V → x ∉ U → u x < v x) :
    CPS (patch U v u) x := by
  by_cases h : x ∈ U
  · apply (hv.max (hw (hi h))).congr
    filter_upwards [ho.mem_nhds h] with z hz
    rw [patch,ite_eq_left hz]
    rfl
  apply hv.congr
  by_cases h' : x ∈ V
  · have he := (hw h').cont.eventually_lt hv.cont (hb h' h)
    filter_upwards [he] with z hz
    simp [patch,max_eq_left hz.le]
  filter_upwards [hc.isOpen_compl.mem_nhds h'] with z hz
  exact (ite_eq_right (mt (@hi z) hz)).symm

theorem improve (hk : IsCompact K) (hh : LowerSemicontinuousOn h K)
    (hx : x ∈ K) {r : ℝ} (hr : 0 < r)
    (hu : ∀ z ∈ K ∩ closedBall x r, CPS u z ∧ u z < h z)
    (hb : ∀ z ∈ K ∩ sphere x r, u z < perron K h z) :
    u x ≤ perron K h x := by
  have ha : K ∩ sphere x r ⊆ K ∩ closedBall x r :=
    inter_subset_inter_right _ sphere_subset_closedBall
  have hc : ContinuousOn u (K ∩ sphere x r) :=
    fun _ hz => (hu _ (ha hz)).1.cont.continuousWithinAt
  obtain ⟨v,hv,he⟩ := compact_below hk hh (hk.inter_right isClosed_sphere)
    inter_subset_left hc.upperSemicontinuousOn hb
  suffices H : Allowed K h (patch (ball x r) v u) by
    exact le_trans (by rw [patch,ite_eq_left (mem_ball_self hr)];exact le_max_right _ _)
      (H.le_perron hx)
  intro z hz
  refine ⟨patch_germ isOpen_ball ball_subset_closedBall isClosed_closedBall (hv z hz).1
    (fun hzc => (hu z ⟨hz,hzc⟩).1) ?_,?_⟩
  · intro hzc hzb
    exact he z ⟨hz,mem_sphere.mpr (le_antisymm (mem_closedBall.mp hzc)
      (not_lt.mp (mt mem_ball.mpr hzb)))⟩
  unfold patch
  split_ifs with hzb
  · exact max_lt (hv z hz).2 (hu z ⟨hz,ball_subset_closedBall hzb⟩).2
  exact (hv z hz).2

end ANNS.ChapterIII.DiskExtension

