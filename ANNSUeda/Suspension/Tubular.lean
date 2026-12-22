module

public import ANNSUeda.Suspension.DefiningLinear
public import ANNSUeda.PullFlat

/-! # ANNS IV.7. Tubular comparison with the suspension of the linear part. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open SmoothCurve
variable {T : Data} {F : S.Surface → T.Surface} {h : ℂ → ℂ}

/-- A holomorphic germ is represented on an open neighbourhood
of the whole curve. -/
def HolNear (T : Data) (F : S.Surface → T.Surface) : Prop :=
  ∀ x ∈ S.center, ∀ᶠ y in 𝓝 x,
    ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ F y

/-- Neither projection nor foliation has to be preserved. The two
ambient maps only have to be inverse germs fixing the zero section. -/
def Tubular : Prop :=
  ∃ (F : S.Surface → S.model.Surface) (G : S.model.Surface → S.Surface),
    (∀ t, F (S.zeroSection t) = S.model.zeroSection t) ∧
    (∀ t, G (S.model.zeroSection t) = S.zeroSection t) ∧
    S.HolNear S.model F ∧ S.model.HolNear S G ∧
    (∀ x ∈ S.center, G ∘ F =ᶠ[𝓝 x] id) ∧
    ∀ x ∈ S.model.center, F ∘ G =ᶠ[𝓝 x] id

theorem along_near (e : S.τ = T.τ) (ha : AnalyticAt ℂ h 0) (h0 : h 0 = 0)
    (a : ∀ z ∈ S.strip, S.Along T F h z) : S.HolNear T F := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := S.center_rep hx
  let g := fun p : ℂ × ℂ => (p.1,h p.2)
  have hp : g (z,0) ∈ T.window :=
    ⟨S.strip_eq T e ▸ hz,by change h 0 ∈ _;rw [h0];exact T.germ.zero⟩
  have hg : ContinuousAt g (z,0) :=
    continuousAt_fst.prodMk ((show ContinuousAt h ((z,(0:ℂ))).2 from ha.continuousAt).comp (continuousAt_snd (p := (z,(0:ℂ)))))
  filter_upwards [(S.chart z).open_source.mem_nhds (S.point_source hz),
    (S.chart_tendsto hz) (hg (T.open_window.mem_nhds hp)),
    (S.chart_tendsto hz).eventually (continuousAt_snd.eventually ha.eventually_analyticAt),
    eventually_eventually_nhds.mpr (S.along_chart hz (a _ hz))] with y hy hw hh he
  have hk : ContDiffAt ℂ ∞ g (S.chart z y) :=
    contDiffAt_fst.prodMk (hh.contDiffAt.comp _ contDiffAt_snd)
  have hf : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (T.point ∘ g) (S.chart z y) :=
    (T.point_hol hw).comp _ hk.contMDiffAt
  exact (hf.comp y (contMDiffAt_of_mem_maximalAtlas (S.chart_maximal z) hy)).congr_of_eventuallyEq he

theorem tubular_of_linearizable (l : S.germ.Linearizable) : S.Tubular := by
  obtain ⟨h,ha,h0,hn,he⟩ := S.conjugate_model.mpr l
  obtain ⟨b,rfl⟩ := Germ.represents ha h0 hn
  let T := S.model
  let F := S.descend T b.e
  let G := T.descend S b.e.symm
  have hb := b.inverse _ b.target
  have a : ∀ z ∈ S.strip,S.Along T F b.e z :=
    fun _ hz => S.descend_along rfl ha.continuousAt h0 he hz
  have g : ∀ z ∈ T.strip,T.Along S G b.e.symm z :=
    fun _ hz => T.descend_along rfl hb.continuousAt b.symm_zero (S.inverse_relation b he) hz
  refine ⟨F,G,(S.along_over (T := T) rfl ha h0 a).fixes,(T.along_over (T := S) rfl hb b.symm_zero g).fixes,
    S.along_near (T := T) rfl ha h0 a,T.along_near (T := S) rfl hb b.symm_zero g,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := S.center_rep hx
    apply S.along_inverse hz (a z hz) (g z hz) ha.continuousAt h0
    filter_upwards [b.e.open_source.mem_nhds b.zero] with y hy using b.e.left_inv hy
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := T.center_rep hx
    apply T.along_inverse hz (g z hz) (a z hz) hb.continuousAt b.symm_zero
    filter_upwards [b.e.open_target.mem_nhds b.target] with y hy using b.e.right_inv hy

end Data

end
end ANNS.ChapterIV.Suspension
