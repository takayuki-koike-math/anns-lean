module

public import ANNS.ChapterIII.DiskMonotonePeak

/-! # ANNS III.2.88. Below the obstacle the Perron envelope admits no strict contact. -/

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

theorem perron_no_contact (hk : IsCompact K) (hh : LowerSemicontinuousOn h K)
    (hx : x ∈ K) (hl : perron K h x < h x) : ¬Contact K (perron K h) x := by
  rintro ⟨f,hf,he,hn⟩
  obtain ⟨b,hb,hb'⟩ := exists_between hl
  have hf' : ∀ᶠ z in 𝓝 x, f z < (b : WithBot ℝ) :=
    hf.upper _ (he.trans_lt (WithBot.coe_lt_coe.mpr hb))
  obtain ⟨D,ho,hxD,hp⟩ := hf
  obtain ⟨V,hV,hxV,_,G,hc,hg,hd,he'⟩ :=
    Mollifier.decreasing_approximation hp ho hxD
  obtain ⟨r,hr,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((hV.eventually_mem hxV).and
    (hf'.and ((eventually_nhdsWithin_iff.mp (hh x hx b hb')).and hn)))
  have hv : K ∩ closedBall x r ⊆ V := fun _ hz => (hi hz.2).1
  have hlt : ∀ z ∈ K ∩ closedBall x r, f z < (h z : WithBot ℝ) := fun _ hz =>
    (hi hz.2).2.1.trans (WithBot.coe_lt_coe.mpr ((hi hz.2).2.2.1 hz.1))
  have hlt' : ∀ z ∈ K ∩ sphere x r, f z < (perron K h z : WithBot ℝ) := by
    intro z hz
    apply (hi (sphere_subset_closedBall hz.2)).2.2.2 hz.1
    intro h
    have : dist z x = r := hz.2
    rw [h,dist_self] at this
    exact hr.ne this
  obtain ⟨j,δ,hδ,hδ',hδ''⟩ := approx_peak (hk.inter_right isClosed_closedBall)
    (hh.mono inter_subset_left) ⟨hx,mem_closedBall_self hr.le⟩
    (hk.inter_right isClosed_sphere) ((perron_lower hk hh).mono inter_subset_left)
    (G := G) (fun j => (hc j).continuousOn.mono hv) (fun _ hz => hd _ (hv hz))
    (inter_subset_inter_right _ sphere_subset_closedBall)
    (he'.mono hv) hlt hlt'
  rw [he,WithBot.coe_lt_coe] at hδ
  exact hδ.not_ge (improve (u := fun z => G j z + δ) hk hh hx hr (fun z hz =>
    ⟨(CPS.of_open hV (hv hz) (hg j) (hc j).continuousOn).add (cps_const _ _),hδ' z hz⟩) hδ'')

end ANNS.ChapterIII.DiskExtension
