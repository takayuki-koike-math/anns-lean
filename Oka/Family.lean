module

public import Oka.Circle

@[expose] public section
/-! Cauchy induction in finite dimensions, retaining arbitrary compact parameters.
All integration takes place over one circle at a time. -/
noncomputable section
open Set Filter Metric Complex
open scoped Topology
namespace Oka.Cauchy
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {T : Type} [TopologicalSpace T] [CompactSpace T]

/-- Analyticity uniform in a compact parameter. -/
def Families (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∀ {T : Type} [TopologicalSpace T] [CompactSpace T] {D : Set E}, IsOpen D →
    ∀ f : E → C(T, ℂ), ContinuousOn (fun p : E × T => f p.1 p.2) (D ×ˢ univ) →
      (∀ t, DifferentiableOn ℂ (fun x => f x t) D) → AnalyticOnNhd ℂ f D

theorem Families.transport (L : E ≃L[ℂ] F) (h : Families F) : Families E := by
  intro T _ _ D hD f hf hd x hx
  have hL : AnalyticOnNhd ℂ (fun y => f (L.symm y)) (L.symm ⁻¹' D) := by
    apply h (hD.preimage L.symm.continuous)
    · exact hf.comp ((L.symm.continuous.comp continuous_fst).prodMk
        continuous_snd).continuousOn (fun _ hp => ⟨hp.1, hp.2⟩)
    · exact fun t => (hd t).comp L.symm.differentiable.differentiableOn (fun _ hy => hy)
  have h' := (hL (L x) (by simpa)).comp (L.analyticAt x)
  simpa only [Function.comp_def, L.symm_apply_apply] using h'

/-- Bundle continuous slices, choosing zero only outside their given domain. -/
def bundle (D : Set E) (f : E → T → ℂ) (h : ∀ x ∈ D, Continuous (f x)) :
    E → C(T, ℂ) := by
  classical
  exact fun x => if hx : x ∈ D then ⟨f x, h x hx⟩ else 0

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompactSpace T] in
theorem bundle_apply {D : Set E} {f : E → T → ℂ} {h : ∀ x ∈ D, Continuous (f x)}
    {x : E} (hx : x ∈ D) (t : T) : bundle D f h x t = f x t := by
  simp [bundle, hx]

theorem Families.lift (h : Families E) {D : Set E} (hD : IsOpen D)
    (f : E → T → ℂ) (hf : ContinuousOn (fun p : E × T => f p.1 p.2) (D ×ˢ univ))
    (hd : ∀ t, DifferentiableOn ℂ (fun x => f x t) D) :
    ∃ g : E → C(T, ℂ), AnalyticOnNhd ℂ g D ∧ ∀ x ∈ D, ∀ t, g x t = f x t := by
  have hc (x : E) (hx : x ∈ D) : Continuous (f x) :=
    hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hx, mem_univ _⟩)
  refine ⟨bundle D f hc, h hD _ ?_ ?_, fun _ hx t => bundle_apply hx t⟩
  · exact hf.congr (fun p hp => bundle_apply hp.1 p.2)
  · exact fun t => (hd t).congr (fun _ hx => bundle_apply hx t)

theorem Families.prod (h : Families E) : Families (E × ℂ) := by
  intro T _ _ D hD f hf hd z hz
  obtain ⟨r, hr, hrD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hz)
  let U := ball z.1 r
  let s := r / 2
  have hs : 0 < s := half_pos hr
  have hU : IsOpen U := isOpen_ball
  have hsub : U ×ˢ closedBall z.2 s ⊆ D := by
    intro w hw
    apply hrD
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hw.1, lt_of_le_of_lt hw.2 (half_lt_self hr)⟩
  let S := sphere z.2 s
  let a : C(T × S, ℂ) := ⟨fun t => t.2.val, continuous_subtypeVal.comp continuous_snd⟩
  have hsph (x : E) (hx : x ∈ U) (t : T × S) : (x, a t) ∈ D :=
    hsub ⟨hx, sphere_subset_closedBall t.2.property⟩
  obtain ⟨g, hg, he⟩ := h.lift hU (fun x t => f (x, a t) t.1)
    (hf.comp (show Continuous (fun p : E × (T × S) => ((p.1, a p.2), p.2.1)) by
      fun_prop).continuousOn (fun p hp => ⟨hsph _ hp.1 _, mem_univ _⟩))
    (fun t => (hd t.1).comp
      (differentiable_id.prodMk (differentiable_const _)).differentiableOn
      (fun x hx => hsph x hx t))
  let k := 2 * (Real.pi : ℂ) * I
  have hk : k ≠ 0 := by simp [k, Real.pi_ne_zero, I_ne_zero]
  let L := integrate T z.2 s hs.le
  let G := fun w : E × ℂ => k⁻¹ • L (Ring.inverse (a - w.2 • 1) * g w.1)
  have ha : ∀ t, a t ≠ z.2 := fun t => sphere_ne (mem_ball_self hs) t.2
  have hG : AnalyticAt ℂ G z := (show AnalyticAt ℂ (fun _ : E × ℂ => k⁻¹) z from analyticAt_const).smul
    ((L.analyticAt _).comp_of_eq (((kernel_analytic a z.2 ha).comp_of_eq analyticAt_snd rfl).mul
      ((hg z.1 (mem_ball_self hr)).comp_of_eq analyticAt_fst rfl)) rfl)
  apply hG.congr
  filter_upwards [(hU.prod isOpen_ball).mem_nhds
    (show z ∈ U ×ˢ ball z.2 s from ⟨mem_ball_self hr, mem_ball_self hs⟩)] with w hw
  ext t
  have haw : ∀ p, a p ≠ w.2 := fun p => sphere_ne hw.2 p.2
  change k⁻¹ * circleFunctional z.2 s hs.le
    ((Ring.inverse (a - w.2 • 1) * g w.1).curry t) = f w t
  rw [circleFunctional_eq _ _ _ _ (fun y => (y - w.2)⁻¹ • f (w.1, y) t) (by
    intro y hy
    change Ring.inverse (a - w.2 • (1 : C(T × S, ℂ))) (t, ⟨y, hy⟩) * g w.1 (t, ⟨y, hy⟩) = _
    rw [kernelInverse_apply _ _ haw, he _ hw.1]
    rfl)]
  have cauchy : (∮ y in C(z.2, s), (y - w.2)⁻¹ • f (w.1, y) t) = k • f w t := by
    apply circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (f := fun y => f (w.1, y) t) countable_empty hw.2
    · exact (hd t).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => hsub ⟨hw.1, hy⟩)
    · intro y hy
      exact ((hd t).differentiableAt (hD.mem_nhds
        (hsub (a := (w.1, y)) ⟨hw.1, ball_subset_closedBall hy.1⟩))).comp y
        ((differentiableAt_const w.1).prodMk differentiableAt_id)
  rw [cauchy, smul_eq_mul, inv_mul_cancel_left₀ hk]

theorem families (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] : Families E := by
  generalize hn : Module.finrank ℂ E = n
  induction n generalizing E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.mp hn
    intro T _ _ D _ f _ _ x _
    exact (show AnalyticAt ℂ (fun _ : E => f x) x from analyticAt_const).congr
      (Eventually.of_forall fun y => congrArg f (Subsingleton.elim x y))
  | succ n ih =>
    let L : E ≃L[ℂ] ((Fin n → ℂ) × ℂ) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [hn, Module.finrank_prod])
    intro T _ _ D hD f hf hd
    have hbase : Families (Fin n → ℂ) := by
      intro S _ _ U hU
      exact ih (Fin n → ℂ) (by simp) hU
    exact Families.transport L (Families.prod hbase) hD f hf hd

theorem analyticOnNhd_of_differentiableOn [FiniteDimensional ℂ E]
    {D : Set E} (hD : IsOpen D) {f : E → ℂ} (hf : DifferentiableOn ℂ f D) :
    AnalyticOnNhd ℂ f D := by
  let g : E → C(Unit, ℂ) := fun x => ContinuousMap.const Unit (f x)
  have hg := families E hD g
    (hf.continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)) (fun _ => hf)
  exact fun x hx => ((ContinuousMap.evalCLM ℂ (M := ℂ) ()).analyticAt (g x)).comp (hg x hx)

end Oka.Cauchy
