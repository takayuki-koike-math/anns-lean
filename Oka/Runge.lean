module

public import Oka.SegmentIntegral

/-! Runge approximation on convex compacta by analytic continuation in a dilation parameter. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]


def dilate (p : V) (z : ℂ) (x : V) : V := p + z • (x - p)

variable {K L : Set V} {p : V} {f : V → ℂ}

@[simp] theorem dilate_zero (p x : V) : dilate p 0 x = p := by simp [dilate]
@[simp] theorem dilate_one (p x : V) : dilate p 1 x = x := by simp [dilate]

theorem dilate_mem (h : Convex ℝ K) (hp : p ∈ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {x : V} (hx : x ∈ K) : dilate p t x ∈ K := by
  have he := h.mapsTo_lineMap hp hx ht
  rw [AffineMap.lineMap_apply_module,sub_smul,one_smul] at he
  unfold dilate
  rw [Complex.coe_smul,smul_sub]
  convert he using 1
  abel

theorem dilate_cont (p : V) : Continuous (fun z : ℂ × V => dilate p z.1 z.2) :=
  continuous_const.add (continuous_fst.smul (continuous_snd.sub continuous_const))

def approxSpace (K L : Set V) : Submodule ℂ C(K,ℂ) where
  carrier := {g | ∃ f : V → ℂ, AnalyticOnNhd ℂ f L ∧ ∀ x : K, g x = f x}
  add_mem' := by
    rintro _ _ ⟨f,hf,he⟩ ⟨g,hg,hk⟩
    exact ⟨fun x => f x + g x,hf.add hg,fun x => congrArg₂ (· + ·) (he x) (hk x)⟩
  zero_mem' := ⟨fun _ => 0,analyticOnNhd_const,fun _ => rfl⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,he⟩
    exact ⟨fun x => c * f x,analyticOnNhd_const.mul hf,fun x => congrArg (c * ·) (he x)⟩

theorem dilate_near (p : V) (hk : IsCompact K) {z : ℂ}
    (h : ∀ x ∈ K, AnalyticAt ℂ f (dilate p z x)) :
    ∀ᶠ t in 𝓝 z, ∀ x ∈ K, AnalyticAt ℂ f (dilate p t x) := by
  apply tube hk
  intro x hx
  exact (dilate_cont p).continuousAt.tendsto.eventually (h x hx).eventually_analyticAt

theorem runge (hk : IsCompact K) (hc : Convex ℝ K) (hl : IsCompact L)
    (hf : AnalyticOnNhd ℂ f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : V → ℂ, AnalyticOnNhd ℂ g L ∧ ∀ x ∈ K, ‖f x - g x‖ < ε := by
  rcases K.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  · exact ⟨fun _ => 0,analyticOnNhd_const,by simp⟩
  let := isCompact_iff_compactSpace.mp hk
  let U := {z : ℂ | ∀ x ∈ K, AnalyticAt ℂ f (dilate p z x)}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr (fun _ h => dilate_near p hk h)
  let T := Complex.ofReal '' Icc (0:ℝ) 1
  have ht : T ⊆ U := by
    rintro _ ⟨t,ht,rfl⟩ x hx
    exact hf _ (dilate_mem hc hp ht hx)
  have h0 : (0:ℂ) ∈ T := ⟨0,left_mem_Icc.mpr zero_le_one,ofReal_zero⟩
  have h1 : (1:ℂ) ∈ T := ⟨1,right_mem_Icc.mpr zero_le_one,ofReal_one⟩
  obtain ⟨g,hg,he⟩ := Cauchy.Families.lift (Cauchy.families ℂ) ho
    (fun z (x : K) => f (dilate p z x))
    (by
      intro q hq
      let m := fun z : ℂ × K => dilate p z.1 z.2
      have hm : Continuous m := (dilate_cont p).comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      exact (ContinuousAt.comp (f := m) (hq.1 q.2 q.2.property).continuousAt
        hm.continuousAt).continuousWithinAt)
    (by
      intro x z hz
      exact ((hz x x.property).comp_of_eq (f := fun t => dilate p t x)
        (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl).differentiableAt.differentiableWithinAt)
  let M := approxSpace K L
  let N := M.topologicalClosure
  have : IsClosed (N : Set C(K,ℂ)) := isClosed_closure
  have ha : AnalyticOnNhd ℂ (N.mkQL ∘ g) T := fun z hz =>
    (N.mkQL.analyticAt _).comp (hg z (ht hz))
  have hz : (N.mkQL ∘ g) =ᶠ[𝓝 (0:ℂ)] fun _ => 0 := by
    have hv : ∀ x ∈ L, AnalyticAt ℂ f (dilate p 0 x) := by simpa using fun _ _ => hf p hp
    filter_upwards [ho.mem_nhds (ht h0),dilate_near p hl hv] with z hu hl'
    change N.mkQL (g z) = 0
    rw [Submodule.mkQL_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    apply M.le_topologicalClosure
    refine ⟨fun x => f (dilate p z x),?_,he z hu⟩
    intro x hx
    exact (hl' x hx).comp_of_eq (f := dilate p z)
      (analyticAt_const.add (analyticAt_const.smul (analyticAt_id.sub analyticAt_const))) rfl
  have hv : N.mkQL (g 1) = 0 := ha.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (isPreconnected_Icc.image _ continuous_ofReal.continuousOn) h0 hz h1
  rw [Submodule.mkQL_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hv
  have hm : g 1 ∈ closure (M : Set C(K,ℂ)) := hv
  obtain ⟨b,⟨u,hu,bu⟩,hb⟩ := Metric.mem_closure_iff.mp hm ε hε
  refine ⟨u,hu,fun x hx => ?_⟩
  rw [dist_eq_norm] at hb
  have h := (ContinuousMap.norm_coe_le_norm (g 1 - b) ⟨x,hx⟩).trans_lt hb
  simpa only [ContinuousMap.sub_apply,he 1 (ht h1),bu,dilate_one] using h

end Oka.Cartan
