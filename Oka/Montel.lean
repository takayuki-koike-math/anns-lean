module

public import Oka.SteinChartRestriction
public import Oka.GrauertDisks
public import Mathlib.Analysis.Complex.Schwarz

/-! Montel compactness in local analytic coordinates. Work in the topology of
pointwise convergence and upgrade to uniform convergence on compact sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Montel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Metric Stein Transfer
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U V : Opens X}



def value (A : Functions X) (U : Opens X) (s : Coeff A.R U) (x : U) := A.ev x s

def regular (A : Functions X) (U : Opens X) (g : U → ℂ) := g ∈ Set.range (value A U)

def ballSet (A : Functions X) (U : Opens X) :=
  {g : U → ℂ | regular A U g ∧ ∀ x, ‖g x‖ ≤ 1}

/-- Ball parametrizations on every open. The analyticity test at their
centres characterizes holomorphic sections. -/
structure Coordinates (A : Functions X) (U : Opens X) where
  n : U → ℕ
  r : U → ℝ
  pos : ∀ p, 0 < r p
  φ : ∀ p : U, (Fin (n p) → ℂ) → U
  centre : ∀ p, φ p 0 = p
  cont : ∀ p, ContinuousOn (φ p) (ball 0 (r p))
  openAt : ∀ p, 𝓝 p ≤ Filter.map (φ p) (𝓝 0)
  forward : ∀ (s : Coeff A.R U) p, DifferentiableOn ℂ (value A U s ∘ φ p) (ball 0 (r p))
  backward : ∀ g : U → ℂ, (∀ p, AnalyticAt ℂ (g ∘ φ p) 0) → regular A U g

def Smooth (A : Functions X) := ∀ U : Opens X, Nonempty (Coordinates A U)

theorem equicont (c : Coordinates A U) (p : U) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 p, ∀ g ∈ closure (ballSet A U), dist (g y) (g p) ≤ ε := by
  apply c.openAt p
  change ∀ᶠ z in 𝓝 0, ∀ g ∈ closure (ballSet A U), dist (g (c.φ p z)) (g p) ≤ ε
  have hm : ContinuousAt (fun z : Fin (c.n p) → ℂ => 2 / c.r p * dist z 0) 0 := by fun_prop
  have hr : 2 / c.r p * dist (0 : Fin (c.n p) → ℂ) 0 < ε := by simpa
  filter_upwards [ball_mem_nhds (0 : Fin (c.n p) → ℂ) (c.pos p),
    hm.eventually (gt_mem_nhds hr)] with z hz hε
  change closure (ballSet A U) ⊆ {g | dist (g (c.φ p z)) (g p) ≤ ε}
  apply closure_minimal
  · rintro _ ⟨⟨s,rfl⟩,hs⟩
    let g := value A U s ∘ c.φ p
    have h : MapsTo g (ball 0 (c.r p)) (closedBall (g 0) 2) := by
      intro x _
      rw [mem_closedBall,dist_eq_norm_sub]
      exact (norm_sub_le _ _).trans ((add_le_add (hs _) (hs _)).trans (by norm_num))
    have e := (Complex.dist_le_div_mul_dist_of_mapsTo_ball (c.forward s p) h hz).trans hε.le
    simp only [Function.comp_apply,c.centre] at e
    exact e
  · exact isClosed_le ((continuous_apply (c.φ p z)).dist (continuous_apply p)) continuous_const

theorem uniform (c : Coordinates A U) {K : Set U} (hk : IsCompact K)
    {g : U → ℂ} (hg : g ∈ closure (ballSet A U)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ f in 𝓝 g, f ∈ closure (ballSet A U) → ∀ x ∈ K, dist (g x) (f x) < ε := by
  have ho (p : U) := mem_nhds_iff.mp (equicont c p (show 0 < ε/3 by positivity))
  choose W hW hw hp using ho
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover W hw (fun x _ => mem_iUnion.mpr ⟨x,hp x⟩)
  have ha : ∀ᶠ f in 𝓝 g, ∀ p ∈ s, dist (g p) (f p) < ε/3 :=
    (s.eventually_all).mpr fun p _ =>
      (isOpen_lt (continuous_const.dist (continuous_apply p)) continuous_const).mem_nhds
        (by simp; positivity)
  filter_upwards [ha] with f hf h x hx
  obtain ⟨p,hp',hxp⟩ := mem_iUnion₂.mp (hs hx)
  have a : dist (g x) (g p) ≤ ε/3 := hW p hxp g hg
  have b : dist (f x) (f p) ≤ ε/3 := hW p hxp f h
  rw [dist_comm] at b
  exact (dist_triangle _ (g p) _).trans_lt (by
    linarith [dist_triangle (g p) (f p) (f x),hf p hp'])

theorem closed (c : Coordinates A U) : IsClosed (ballSet A U) := by
  apply isClosed_of_closure_subset
  intro g hg
  constructor
  · apply c.backward
    intro p
    let r := c.r p / 2
    have hr : 0 < r := half_pos (c.pos p)
    let D := closedBall (0 : Fin (c.n p) → ℂ) r
    have hd : D ⊆ ball 0 (c.r p) := closedBall_subset_ball (half_lt_self (c.pos p))
    have hk := (isCompact_closedBall (0 : Fin (c.n p) → ℂ) r).image_of_continuousOn
      ((c.cont p).mono hd)
    let e (i : ℕ) := (1/2:ℝ)^i
    have get (i : ℕ) : ∃ f ∈ ballSet A U, ∀ x ∈ D,
        dist ((g ∘ c.φ p) x) ((f ∘ c.φ p) x) < e i := by
      obtain ⟨f,hf,he⟩ := ((mem_closure_iff_frequently.mp hg).and_eventually
        (uniform c hk hg (ε := e i) (by unfold e; positivity))).exists
      exact ⟨f,hf,fun x hx => he (subset_closure hf) _ (mem_image_of_mem _ hx)⟩
    choose F hF hm using get
    have he : Tendsto e atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hl : TendstoUniformlyOn (fun i => F i ∘ c.φ p) (g ∘ c.φ p) atTop D := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [he.eventually (gt_mem_nhds hε)] with i hi x hx
      exact (hm i x hx).trans hi
    have diff (i : ℕ) : DifferentiableOn ℂ (F i ∘ c.φ p) (ball 0 r) := by
      obtain ⟨s,hs⟩ := (hF i).1
      rw [← hs]
      exact (c.forward s p).mono (ball_subset_closedBall.trans hd)
    exact Cauchy.analyticOnNhd_of_differentiableOn isOpen_ball
      (Preparation.holomorphic_locally_uniform_limit_fderiv isOpen_ball diff
      (hl.mono ball_subset_closedBall).tendstoLocallyUniformlyOn).1 _
        (mem_ball_self hr)
  · intro p
    exact closure_minimal (s := ballSet A U) (t := {f : U → ℂ | ‖f p‖ ≤ 1}) (fun _ h => h.2 p)
      (isClosed_le (continuous_apply p).norm continuous_const) hg

theorem compact (c : Coordinates A U) : IsCompact (ballSet A U) := by
  apply (isCompact_pi_infinite (fun _ : U => isCompact_closedBall (0:ℂ) 1)).of_isClosed_subset
    (closed c)
  intro f hf x
  simpa [mem_closedBall] using hf.2 x

end Oka.Grauert.Montel
