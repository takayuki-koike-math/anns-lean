module

public import ANNS.ChapterIII.BumpLeviPolynomial

/-! # ANNS III.2.158. Holomorphic lower supports, uniform under perturbation on compact sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Metric
variable {K : Set (H n)} {B : Hess n}

/-- Strict convexity after subtraction of a fixed holomorphic polynomial,
    tested on a compact set. -/
def PositiveOn (B : Hess n) (f : H n → ℝ) (K : Set (H n)) : Prop :=
  ∀ x ∈ K, ContDiffAt ℝ 2 f x ∧ Positive (hessian (f - bilSq (correction B)) x)

theorem positive_near (a : ContDiffAt ℝ 2 f x) (b : StrictAt (Plane.ofReal f) x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y ∧ Positive (hessian (corrected f x) y) := by
  have d : ContDiffAt ℝ 2 (corrected f x) x := a.sub (bilSq_smooth _).contDiffAt
  exact (a.eventually (by norm_num)).and
    ((continuousAt_hessian d).eventually (isOpen_positive.mem_nhds (positive_corrected a b)))

theorem PositiveOn.mono (p : PositiveOn B f K) (i : D ⊆ K) : PositiveOn B f D :=
  fun x hx => p x (i hx)

/-- A uniform C² perturbation in one prescribed direction on a compact
    set. The same quadratic polynomial continues to work. -/
theorem PositiveOn.perturb (p : PositiveOn B f K) (k : IsCompact K)
    (e : ∀ z ∈ K, ContDiffAt ℝ 2 g z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → PositiveOn B (fun z => f z - t * g z) K := by
  let v := f - bilSq (correction B)
  have d (z) (hz : z ∈ K) : ContDiffAt ℝ 2 v z :=
    (p z hz).1.sub (bilSq_smooth _).contDiffAt
  have o : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ K, Positive (hessian v z - t • hessian g z) := by
    apply k.eventually_forall_of_forall_eventually
    intro z hz
    have a : ∀ᶠ r : ℝ × H n in 𝓝 (0,z), ∀ w ∈ Metric.sphere (0 : H n) 1,
        0 < hessian v r.2 w w - r.1 * hessian g r.2 w w := by
      apply (isCompact_sphere (0 : H n) 1).eventually_forall_of_forall_eventually
      intro w hw
      have c₁ : ContinuousAt (fun r : (ℝ × H n) × H n => hessian v r.1.2) ((0,z),w) :=
        (continuousAt_hessian (d z hz)).comp (f := fun r : (ℝ × H n) × H n => r.1.2) continuousAt_fst.snd
      have c₂ : ContinuousAt (fun r : (ℝ × H n) × H n => hessian g r.1.2) ((0,z),w) :=
        (continuousAt_hessian (e z hz)).comp (f := fun r : (ℝ × H n) × H n => r.1.2) continuousAt_fst.snd
      have c : ContinuousAt (fun r : (ℝ × H n) × H n =>
          hessian v r.1.2 r.2 r.2 - r.1.1 * hessian g r.1.2 r.2 r.2) ((0,z),w) :=
        ((c₁.clm_apply continuousAt_snd).clm_apply continuousAt_snd).sub
          (continuousAt_fst.fst.mul ((c₂.clm_apply continuousAt_snd).clm_apply continuousAt_snd))
      have q : w ≠ 0 := by intro h; simp [h] at hw
      exact c.eventually (lt_mem_nhds (by simpa [v] using (p z hz).2 w q))
    filter_upwards [a] with r hr
    exact positive_of_on_sphere _ hr
  obtain ⟨ε,i,l⟩ := Metric.eventually_nhds_iff.mp o
  refine ⟨ε,i,fun t ht z hz => ?_⟩
  have j := l (show dist t 0 < ε by simpa [Real.dist_eq] using ht) z hz
  refine ⟨(p z hz).1.sub (contDiffAt_const.mul (e z hz)),?_⟩
  have h : (fun y => f y - t * g y) - bilSq (correction B) = fun y => v y - t * g y :=
    funext fun y => sub_right_comm _ _ _
  rw [h,hessian_sub_smul (d z hz) (e z hz)]
  exact j

theorem affine_lower (c : ConvexOn ℝ D f) (a : DifferentiableAt ℝ f x)
    (u : x ∈ D) (v : y ∈ D) :
    fderiv ℝ f x (y-x) ≤ f y - f x := by
  let l : ℝ →ᵃ[ℝ] H n := AffineMap.lineMap x y
  have r : HasDerivAt (f ∘ l) (fderiv ℝ f x (y-x)) (0:ℝ) := by
    simpa [l,Function.comp_def] using
      (hasDerivAt_line (x := x) (y := y) (t := (0:ℝ)) (f := f) (by simpa using a))
  have d := (c.comp_affineMap l).le_slope_of_hasDerivAt
    (show (0:ℝ) ∈ l ⁻¹' D by simpa [l] using u)
    (show (1:ℝ) ∈ l ⁻¹' D by simpa [l] using v) zero_lt_one r
  simpa [l,slope_def_field] using d

def HasSupports (f : H n → ℝ) (D : Set (H n)) : Prop :=
  ∀ x ∈ D, ∃ L : H n → ℂ, (∀ y, AnalyticAt ℂ L y) ∧ (L x).re = f x ∧
    ∀ y ∈ D, (L y).re ≤ f y

theorem PositiveOn.supports (p : PositiveOn B f D) (o : IsOpen D)
    (c : Convex ℝ D) : HasSupports f D := by
  let v := f - bilSq (correction B)
  have d (z) (hz : z ∈ D) : ContDiffAt ℝ 2 v z :=
    (p z hz).1.sub (bilSq_smooth _).contDiffAt
  have h : ConvexOn ℝ D v := by
    apply convexOn_of_hessian_nonneg c o (fun z hz => (d z hz).contDiffWithinAt)
    intro z hz w
    by_cases r : w = 0
    · simp [r]
    exact ((p z hz).2 w r).le
  intro x hx
  let L := linearPart (fderiv ℝ v x)
  refine ⟨fun y => holQuad B y + v x + L (y-x),fun y => ?_,?_,?_⟩
  · exact ((holQuad_analytic B y).add analyticAt_const).add
      ((L.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  · simp [v,correction_eq]
  · intro y hy
    have u := affine_lower h ((d x hx).differentiableAt (by norm_num)) hx hy
    simp only [L,Complex.add_re,Complex.ofReal_re,linearPart_re]
    simp only [v,Pi.sub_apply,correction_eq] at u ⊢
    linarith

end ANNS.ChapterIII.Bumping.Support
