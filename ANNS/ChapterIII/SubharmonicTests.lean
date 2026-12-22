module

public import ANNS.ChapterIII.AnalyticUpperTests
public import ANNS.ChapterIII.CartanContinuous

/-! # ANNS §2.10. Subharmonicity and plurisubharmonicity by real parts of analytic functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Comparison

open ANNS.OneVariable InnerProductSpace MeasureTheory Metric Filter Set Real
open Plurisubharmonic ComplexTangent
open scoped Topology ComplexConjugate ContDiff Laplacian
variable {U : Set ℂ} {u : ℂ → ℝ} {g : ℂ → ℂ} {z x : ℂ} {r ε : ℝ}

theorem NoTouch.translate (h : NoTouch u (x+z)) : NoTouch (fun y => u (y+z)) x := by
  intro g a ε e b
  have d : AnalyticAt ℂ (fun y => g (y-z)) (x+z) :=
    a.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp)
  refine h _ d ε e ?_
  have t : Tendsto (fun y => y-z) (𝓝 (x+z)) (𝓝 x) :=
    (continuousAt_id.sub continuousAt_const).tendsto.trans_eq (by simp)
  filter_upwards [t.eventually b] with y hy
  simpa only [sub_add_cancel,add_sub_cancel_right,sub_sub,add_comm z x] using hy

theorem subharmonic (o : IsOpen U) (k : ContinuousOn u U)
    (h : ∀ x ∈ U, NoTouch u x) : SubharmonicOn (Plane.ofReal u) U := by
  apply Plane.of_mean o k
  intro z hz
  filter_upwards [small_discs (o.mem_nhds hz)] with r hr
  have d : MapsTo (fun y => y + z) (closedBall (0:ℂ) r) U := by
    intro y hy
    exact hr.2 (by simpa [mem_closedBall,dist_eq_norm] using hy)
  rw [← circleAverage_map_add_const]
  simpa only [Function.comp_apply,Pi.add_apply,id_eq,zero_add] using
    mean_zero (u := fun y => u (y+z)) hr.1 (k.comp (continuous_id.add continuous_const).continuousOn d)
      (fun x hx => (h _ (d (ball_subset_closedBall hx))).translate)

theorem plurisubharmonic {n : ℕ} {V : Set (H n)} {f : H n → ℝ}
    (o : IsOpen V) (k : ContinuousOn f V)
    (h : ∀ a v : H n, v ≠ 0 → ∀ z : ℂ, line a v z ∈ V → NoTouch (f ∘ line a v) z) :
    Psh V (Plane.ofReal f) := by
  refine ⟨Plane.upper_iff.mpr k.upperSemicontinuousOn,fun a v hv => ?_⟩
  exact subharmonic (o.preimage (line_cont a v))
    (k.comp (line_cont _ _).continuousOn (mapsTo_preimage _ _)) (h a v hv)

end ANNS.ChapterIII.Cartan.Comparison


