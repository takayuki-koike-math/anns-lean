module

public import ANNS.ChapterIII.WeierstrassFiniteSamples
public import ANNS.ChapterIII.WeierstrassRationalPath
public import ANNS.ChapterIII.WeierstrassShearLine

/-! # One analytic shear working simultaneously on finitely many boxes -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open Metric
variable {k : ℕ} {I : Type} [Finite I]
  {p : I → Space k} {r : I → ℝ} {F : I → Space k → ℝ}

/-- Sample all horizontal starting points in finitely many overlapping boxes.
The curve will be analytic even outside the boxes. -/
theorem sample_curve (hr : ∀ i, 0 < r i)
    (hf : ∀ i, AnalyticOnNhd ℝ (F i) (ball (p i) (4 * r i)))
    (hn : ∀ i, ¬ ∀ᶠ q in 𝓝 (p i), F i q = 0) {ε : ℝ}
    (he : 0 < ε) (hs : ∀ i, ε < r i) :
    ∃ g : ℝ → Base k, (∀ s, AnalyticAt ℝ g s) ∧ (∀ s, ‖g s‖ < ε) ∧
      ∀ i u, dist u (p i).1 ≤ 2*r i → ∃ s : ℝ, dist s (p i).2 < r i ∧ F i (u+g s,s) ≠ 0 := by
  let _ : TopologicalSpace I := ⊥
  let _ : DiscreteTopology I := ⟨rfl⟩
  let D := fun i => ({i} : Set I) ×ˢ closedBall (p i).1 (2*r i)
  let K := ⋃ i, D i
  have hk : IsCompact K := isCompact_iUnion fun i => isCompact_singleton.prod (isCompact_closedBall _ _)
  let R (q : I × Base k) (s : ℝ) (v : Base k) :=
    dist s (p q.1).2 < r q.1 ∧ F q.1 (q.2+v,s) ≠ 0
  have good : ∀ x ∈ K, ∃ (U : Set (I × Base k)) (V : Set ℝ) (v : Base k),
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ V.Nonempty ∧ ‖v‖ < ε ∧
        ∀ y ∈ U, ∀ s ∈ V, R y s v := by
    rintro ⟨i,u⟩ hx
    obtain ⟨j,heq,hj⟩ := mem_iUnion.mp hx
    change i = j at heq
    subst j
    have hu : dist u (p i).1 ≤ 2*r i := hj
    obtain ⟨s,v,hs',hv,hh⟩ := sample_exists (hr i) he (hs i) (hf i) (hn i) hu
    have hm : (u+v,s) ∈ ball (p i) (4*r i) := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      have ht : dist (u+v) (p i).1 ≤ ‖v‖ + dist u (p i).1 := by
        simpa only [dist_eq_norm,add_sub_cancel_left] using dist_triangle (u+v) u (p i).1
      change dist (u+v) _ < _ ∧ dist s _ < _
      constructor <;> linarith [hs i]
    let L : Space k → Space k := fun q => (q.1+v,q.2)
    have hl : Continuous L := (continuous_fst.add continuous_const).prodMk continuous_snd
    have hd1 : ∀ᶠ q : Space k in 𝓝 (u,s), dist q.2 (p i).2 < r i :=
      (continuous_snd.tendsto (u,s)).eventually
        (show ∀ᶠ t in 𝓝 s, dist t (p i).2 < r i from isOpen_ball.mem_nhds hs')
    have hc : ContinuousAt (F i ∘ L) (u,s) := (hf i (L (u,s)) hm).continuousAt.comp (x := (u,s)) hl.continuousAt
    have hd : ∀ᶠ q : Space k in 𝓝 (u,s), R (i,q.1) q.2 v :=
      hd1.and (hc.eventually_ne (show (F i ∘ L) (u,s) ≠ 0 from hh))
    obtain ⟨A,B,ha,hu',hb,hs'',hsu⟩ := mem_nhds_prod_iff'.mp hd
    refine ⟨{i} ×ˢ A,B,v,(isOpen_discrete _).prod ha,⟨rfl,hu'⟩,hb,⟨s,hs''⟩,hv,?_⟩
    rintro ⟨j,b⟩ ⟨hij,hb'⟩ t ht
    change j = i at hij
    subst j
    exact hsu (a := (b,t)) ⟨hb',ht⟩
  obtain ⟨J,t,a,v,hi,hv,hR⟩ := finite_samples hk good
  obtain ⟨g,hg,hb,heq⟩ := bounded_interpolation he hi hv
  refine ⟨g,hg,hb,?_⟩
  intro i u hu
  obtain ⟨j,hj⟩ := hR (i,u) (mem_iUnion.mpr ⟨i,rfl,hu⟩)
  exact ⟨a j,by rw [heq]; exact hj⟩

/-- A single analytic change of coordinates, simultaneously regular
in the vertical variable throughout each of the smaller boxes. -/
theorem common_shear (hr : ∀ i, 0 < r i)
    (hf : ∀ i, AnalyticOnNhd ℝ (F i) (ball (p i) (4 * r i)))
    (hn : ∀ i, ¬ ∀ᶠ q in 𝓝 (p i), F i q = 0) :
    ∃ e : Space k ≃ₜ Space k, (∀ x, AnalyticAt ℝ e x) ∧
      ∀ i x, e x ∈ ball (p i) (r i) →
        ¬ ∀ᶠ w in 𝓝 (0 : ℝ), F i (e (x + (0,w))) = 0 := by
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ε < r i :=
    eventually_all.mpr fun i => (gt_mem_nhds (hr i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,he,hs⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and hε).exists
  obtain ⟨g,hg,hb,hh⟩ := sample_curve hr hf hn he hs
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  let e : Space k ≃ₜ Space k :=
    { toFun := fun x => (x.1+g x.2,x.2)
      invFun := fun x => (x.1-g x.2,x.2)
      left_inv := fun x => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun x => Prod.ext (sub_add_cancel _ _) rfl
      continuous_toFun := (continuous_fst.add (hc.comp continuous_snd)).prodMk continuous_snd
      continuous_invFun := (continuous_fst.sub (hc.comp continuous_snd)).prodMk continuous_snd }
  refine ⟨e,?_,?_⟩
  · intro x
    have h1 : AnalyticAt ℝ (Prod.fst : Space k → Base k) x :=
      (ContinuousLinearMap.fst ℝ (Base k) ℝ).analyticAt _
    have h2 : AnalyticAt ℝ (Prod.snd : Space k → ℝ) x :=
      (ContinuousLinearMap.snd ℝ (Base k) ℝ).analyticAt _
    exact (h1.add ((hg x.2).comp h2)).prod h2
  rintro i ⟨u,t⟩ hx
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hx
  change dist (u + g t) (p i).1 < r i ∧ dist t (p i).2 < r i at hx
  have hu : dist u (p i).1 < 2*r i := by
    have h : dist u (u+g t) = ‖g t‖ := by rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
    linarith only [dist_triangle u (u+g t) (p i).1,h,hb t,hs i,hx.1]
  change ¬ ∀ᶠ w in 𝓝 (0 : ℝ), F i (u + 0 + g (t+w),t+w) = 0
  rw [add_zero]
  exact
    shear_line (hr i) he (hs i) (hf i) hg hb hu (hh _ _ hu.le) t hx.2

end ANNS.ChapterIII.Triangulations.WeierstrassLift
