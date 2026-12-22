module

public import ANNS.ChapterIII.KazamaCurveChart

/-! # ANNS III.2.198. The complex structure on the base and holomorphicity of the projection -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 945000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.BaseCurve

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) {x y : ℂ × ℂ}
variable {C D : Set ℂ}

open Hypersurface (plane)

theorem change_frame (S T : Slice a) {v : Curve A}
    (h : v ∈ (frame A S).e.source) (k : v ∈ (frame A T).e.source) :
    Chart.RegularAt (frame A S) (frame A T) id v := by
  rw [frame_source] at h k
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,e⟩ := k
  obtain ⟨n,rfl⟩ := (q_fibres A (S.nz hz) (T.nz hw)).mp e.symm
  refine ⟨continuousAt_id,?_⟩
  rw [frame_apply A S hz]
  let g := fun x : H 1 => a^n * plane x
  have l : AnalyticAt ℂ g (plane.symm z) := analyticAt_const.mul (plane.analyticAt _)
  have d : g (plane.symm z) ∈ T.D := by simpa only [g,ContinuousLinearEquiv.apply_symm_apply]
  have i : plane (plane.symm z) ∈ S.D := by rwa [ContinuousLinearEquiv.apply_symm_apply]
  apply ((plane.symm.analyticAt _).comp l).congr
  filter_upwards [l.continuousAt.eventually (T.op.eventually_mem d),
    (plane.continuous.continuousAt).eventually (S.op.eventually_mem i)] with x hx j
  change plane.symm (g x) = (frame A T).e (q A (plane x))
  exact (frame_apply A T hx).symm.trans
    (congrArg (frame A T).e (q_iter A n (S.nz j)))

def curveAtlas : Atlas (Curve A) where
  chart v := frame A (has_frame A v).choose
  mem v := (has_frame A v).choose_spec
  transition _ _ := change_frame A _ _

theorem pure_one : (curveAtlas A).Pure 1 := fun _ => rfl
theorem curve_manifold : IsComplexManifold (curveAtlas A).object := (curveAtlas A).manifold
theorem admits_frame (S : Slice a) : (curveAtlas A).Admits (frame A S) := by
  intro v hv
  exact ⟨change_frame A _ _ ((curveAtlas A).mem v) hv,
    change_frame A _ _ hv ((curveAtlas A).mem v)⟩

include A in
theorem around (hz : z ≠ 0) : ∃ S : Slice a, z ∈ S.D := by
  have p := norm_pos_iff.mpr hz
  have h : ‖z‖ / ‖a‖ < ‖z‖ :=
    (div_lt_iff₀ A.amp).mpr (by simpa using mul_lt_mul_of_pos_left A.large p)
  obtain ⟨s,i,j⟩ := exists_between h
  have k : ‖z‖ < ‖a‖*s := by rw [mul_comm];exact (div_lt_iff₀ A.amp).mp i
  exact ⟨sliceOf ((div_pos p A.amp).trans i) le_rfl,j,k⟩

theorem q_good {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Curve A → E) (hz : z ≠ 0) :
    (curveAtlas A).Good f (q A z) ↔ AnalyticAt ℂ (f ∘ q A) z := by
  obtain ⟨S,h⟩ := around A hz
  rw [Atlas.good_iff (admits_frame A S) (in_area A S h),Atlas.InChart,frame_apply A S h]
  change AnalyticAt ℂ ((f ∘ q A) ∘ plane) (plane.symm z) ↔ _
  constructor
  · intro g
    simpa only [Function.comp_assoc,ContinuousLinearEquiv.self_comp_symm,Function.comp_id] using
      g.comp (plane.symm.analyticAt z)
  intro g
  have i : AnalyticAt ℂ (f ∘ q A) (plane (plane.symm z)) := by simpa
  exact i.comp (plane.analyticAt _)

variable (hu : ‖u‖ = 1)

theorem projection_good {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : Total A hu} {f : Curve A → E} (h : (curveAtlas A).Good f (projection A hu v)) :
    (atlas A hu).Good (f ∘ projection A hu) v := by
  obtain ⟨x,i,_,rfl⟩ := representative A hu v
  have e : x ∈ upstairs := norm_pos_iff.mp (A.hpos.trans_le i)
  rw [projection_apply A hu e] at h
  apply (good_iff A hu _ e).mpr
  have j : AnalyticAt ℂ (f ∘ q A) x.1 := (q_good A f (z:=x.1) e).mp h
  apply (j.comp (analyticAt_fst (p:=x))).congr
  filter_upwards [open_upstairs.eventually_mem e] with y hy
  exact congrArg f (projection_apply A hu hy).symm

theorem projection_regular : (atlas A hu).Regular (curveAtlas A) (projection A hu) := by
  intro v
  let B := curveAtlas A
  let p := projection A hu v
  apply (Atlas.regularAt_iff (B.admits_chart p) (B.mem p)).mpr
  refine ⟨(projection_cont A hu).continuousAt,?_⟩
  exact Atlas.good_pi.mp (projection_good A hu (f:=(B.chart p).e) (v:=v)
    (Atlas.good_chart (B.admits_chart p) (B.mem p)))

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
