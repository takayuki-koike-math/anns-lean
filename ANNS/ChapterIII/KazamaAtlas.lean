module

public import ANNS.ChapterIII.KazamaChart
public import ANNS.ChapterIII.ComplexManifold

/-! # ANNS III.2.199. Holomorphic changes of coordinates and sections on the suspension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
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
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}

theorem iter_analytic (a u : ℂ) (n : ℤ) (x : ℂ × ℂ) : AnalyticAt ℂ (iterate a u n) x :=
  (analyticAt_const.mul analyticAt_fst).prod (analyticAt_const.mul analyticAt_snd)

theorem transition (C D : Cell a) {v : Total A hu}
    (h : v ∈ (localChart A hu C).e.source) (k : v ∈ (localChart A hu D).e.source) :
    Chart.RegularAt (localChart A hu C) (localChart A hu D) id v := by
  rw [chart_source] at h k
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,e⟩ := k
  obtain ⟨n,rfl⟩ := (π_fibres A hu (C.sub hx) (D.sub hy)).mp e.symm
  refine ⟨continuousAt_id,?_⟩
  rw [chart_apply A hu C hx]
  let f := iterate a u n ∘ coords
  have b : AnalyticAt ℂ f (coords.symm x) := (iter_analytic _ _ _ _).comp (coords.analyticAt _)
  have hD : f (coords.symm x) ∈ D.D := by
    simp only [f,comp_apply,ContinuousLinearEquiv.apply_symm_apply]
    exact hy
  have hC : coords (coords.symm x) ∈ C.D := by rwa [ContinuousLinearEquiv.apply_symm_apply]
  apply ((coords.symm.analyticAt _).comp b).congr
  filter_upwards [b.continuousAt.eventually (D.op.eventually_mem hD),
    (coords.continuous.continuousAt).eventually (C.op.eventually_mem hC)] with z hz j
  change coords.symm (iterate a u n (coords z)) = (localChart A hu D).e (π A hu (coords z))
  exact (chart_apply A hu D hz).symm.trans
    (congrArg (localChart A hu D).e (π_iter A hu n (C.sub j)))

def atlas : Atlas (Total A hu) where
  chart x := localChart A hu (covered A hu x).choose
  mem x := (covered A hu x).choose_spec
  transition _ _ := transition A hu _ _

theorem pure_two : (atlas A hu).Pure 2 := fun _ => rfl
theorem manifold : IsComplexManifold (atlas A hu).object := (atlas A hu).manifold
theorem admits (C : Cell a) : (atlas A hu).Admits (localChart A hu C) := by
  intro x hx
  exact ⟨transition A hu _ _ ((atlas A hu).mem x) hx,
    transition A hu _ _ hx ((atlas A hu).mem x)⟩

include A in
theorem charts_above (hx : x ∈ upstairs) : ∃ C : Cell a,x ∈ C.D := by
  have p : 0 < ‖x.1‖ := norm_pos_iff.mpr hx
  have h : ‖x.1‖ / ‖a‖ < ‖x.1‖ :=
    (div_lt_iff₀ A.amp).mpr (by simpa using mul_lt_mul_of_pos_left A.large p)
  obtain ⟨s,i,j⟩ := exists_between h
  have k : ‖x.1‖ < ‖a‖*s := by rw [mul_comm];exact (div_lt_iff₀ A.amp).mp i
  exact ⟨cell (a:=a) ⊤ ((div_pos p A.amp).trans i) le_rfl,⟨j,k⟩,trivial⟩

theorem good_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Total A hu → E) (hx : x ∈ upstairs) :
    (atlas A hu).Good f (π A hu x) ↔ AnalyticAt ℂ (f ∘ π A hu) x := by
  obtain ⟨C,h⟩ := charts_above A hx
  rw [Atlas.good_iff (admits A hu C) (in_region A hu C h),Atlas.InChart,chart_apply A hu C h]
  change AnalyticAt ℂ ((f ∘ π A hu) ∘ coords) (coords.symm x) ↔ _
  constructor
  · intro g
    simpa only [Function.comp_assoc,ContinuousLinearEquiv.self_comp_symm,Function.comp_id] using
      g.comp (coords.symm.analyticAt x)
  intro g
  have b : AnalyticAt ℂ (f ∘ π A hu) (coords (coords.symm x)) := by simpa
  exact b.comp (coords.analyticAt _)

end ANNS.ChapterIII.Kazama.Suspension


