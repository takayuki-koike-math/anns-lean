module

public import Oka.Montel
public import Oka.GrauertL1

/-! The compact-open seminorms on a smooth analytic base form a complete multiplicatively convex gauge. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Montel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Metric Summation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W T : Opens Y} {p : Y}


abbrev Values (U : Opens Y) := ∀ K : Compacts U, C(K,ℂ)

def samples (B : Functions Y) (U : Opens Y) : Coeff B.R U →+ Values U where
  toFun a _K := ⟨fun y => B.ev y.val a,(B.cont a).comp continuous_subtypeVal⟩
  map_zero' := funext fun _K => ContinuousMap.ext fun y => map_zero (B.ev y.val)
  map_add' a b := funext fun _K => ContinuousMap.ext fun y => map_add (B.ev y.val) a b

def sample (x : Values U) (p : U) : ℂ :=
  x ⟨{p},isCompact_singleton⟩ ⟨p,rfl⟩

theorem consistent {x : Values U} (hx : x ∈ closure (range (samples B U))) (K : Compacts U)
    (p : K) : x K p = sample x p.val := by
  apply closure_minimal (s := range (samples B U))
    (t := {y : Values U | y K p = sample y p.val}) _ _ hx
  · rintro _ ⟨a,rfl⟩
    rfl
  · unfold sample
    exact isClosed_eq (by fun_prop) (by fun_prop)

theorem limit_regular (c : Coordinates B U) {x : Values U}
    (hx : x ∈ closure (range (samples B U))) : regular B U (sample x) := by
  apply c.backward
  intro p
  let r := c.r p / 2
  have hr : 0 < r := half_pos (c.pos p)
  let D := closedBall (0 : Fin (c.n p) → ℂ) r
  have hd : D ⊆ ball 0 (c.r p) := closedBall_subset_ball (half_lt_self (c.pos p))
  let K : Compacts U := ⟨c.φ p '' D,(isCompact_closedBall _ _).image_of_continuousOn
    ((c.cont p).mono hd)⟩
  let e (i : ℕ) := (1/2:ℝ)^i
  have get (i : ℕ) : ∃ a : Coeff B.R U, dist (x K) (samples B U a K) < e i := by
    have he : 0 < e i := by unfold e; positivity
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
      ((continuous_apply K).continuousAt.eventually (ball_mem_nhds (x K) he))).exists
    exact ⟨a,by rw [dist_comm]; exact ha⟩
  choose a ha using get
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl : TendstoUniformlyOn (fun i => value B U (a i) ∘ c.φ p)
      (sample x ∘ c.φ p) atTop D := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [he.eventually (gt_mem_nhds hε)] with i hi y hy
    let z : K := ⟨_,mem_image_of_mem _ hy⟩
    change dist (sample x z.val) (samples B U (a i) K z) < ε
    rw [← consistent hx K z]
    exact (ContinuousMap.dist_apply_le_dist z).trans_lt ((ha i).trans hi)
  have diff (i : ℕ) : DifferentiableOn ℂ (value B U (a i) ∘ c.φ p) (ball 0 r) :=
    (c.forward _ p).mono (ball_subset_closedBall.trans hd)
  exact Cauchy.analyticOnNhd_of_differentiableOn isOpen_ball
    (Preparation.holomorphic_locally_uniform_limit_fderiv isOpen_ball diff
    (hl.mono ball_subset_closedBall).tendstoLocallyUniformlyOn).1 _ (mem_ball_self hr)

def gauge (c : Coordinates B U) : Gauge (Coeff B.R U) where
  ι := Compacts U
  T K := C(K,ℂ)
  ng _ := inferInstance
  complete _ := inferInstance
  j := samples B U
  inj := fun a b h => B.ext fun x => congrArg (fun z => sample z x) h
  closed := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨a,ha⟩ := limit_regular c hx
    refine ⟨a,?_⟩
    funext K
    apply ContinuousMap.ext
    intro p
    exact (congrFun ha p.val).trans (consistent hx K p).symm
  mul K a b := by
    change ‖samples B U (a*b) K‖ ≤ _
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro p
    change ‖B.ev p.val (a*b)‖ ≤ _
    rw [map_mul,norm_mul]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm (samples B U a K) p)
      (ContinuousMap.norm_coe_le_norm (samples B U b K) p) (norm_nonneg _) (norm_nonneg _)

end Oka.Grauert.Montel
