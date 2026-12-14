module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic

/-! # ANNS I.4.7: convexity and the Hessian

The Hessian is first represented as the continuous bilinear second Fréchet
derivative. Its value on `(v,v)` is the coordinate quadratic form in ANNS.
We reduce the multivariable convexity criterion to mathlib's one-variable
criterion along affine lines.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace ANNS.Convexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate-free Hessian, with the derivative variables in curried form. -/
noncomputable def hessian (f : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) x

theorem hasDerivAt_line {f : E → ℝ} {x y : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f (AffineMap.lineMap x y t)) :
    HasDerivAt (fun t : ℝ => f (AffineMap.lineMap x y t))
      (fderiv ℝ f (AffineMap.lineMap x y t) (y - x)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap

theorem hasDerivAt_line_fderiv {f : E → ℝ} {x y : E} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (AffineMap.lineMap x y t)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (AffineMap.lineMap x y t) (y - x))
      (hessian f (AffineMap.lineMap x y t) (y - x) (y - x)) t := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (AffineMap.lineMap x y t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have h := (hdf.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap).clm_apply
    (hasDerivAt_const t (y - x))
  simpa [hessian] using h

theorem convexOn_of_hessian_nonneg {s : Set E} (hs : Convex ℝ s) (ho : IsOpen s)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f s)
    (hH : ∀ x ∈ s, ∀ v : E, 0 ≤ hessian f x v v) : ConvexOn ℝ s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  have hmaps := hs.mapsTo_lineMap hx hy
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 2 f (AffineMap.lineMap x y t) :=
    hf.contDiffAt (ho.mem_nhds (hmaps ht))
  have hc : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t => f (AffineMap.lineMap x y t)) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (hf.continuousOn.comp AffineMap.lineMap_continuous.continuousOn hmaps)
      (f' := fun t => fderiv ℝ f (AffineMap.lineMap x y t) (y - x))
      (f'' := fun t => hessian f (AffineMap.lineMap x y t) (y - x) (y - x))
    · intro t ht
      exact (hasDerivAt_line ((hd t (interior_subset ht)).differentiableAt (by norm_num))).hasDerivWithinAt
    · intro t ht
      exact (hasDerivAt_line_fderiv (hd t (interior_subset ht))).hasDerivWithinAt
    · intro t ht
      exact hH _ (hmaps (interior_subset ht)) _
  have hh := hc.2 (show (0 : ℝ) ∈ Icc 0 1 by simp) (show (1 : ℝ) ∈ Icc 0 1 by simp) ha hb hab
  simpa [AffineMap.lineMap_apply_module, show 1 - b = a by linarith] using hh

theorem hessian_nonneg_of_convexOn {s : Set E} (ho : IsOpen s)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f s) (hc : ConvexOn ℝ s f)
    {x : E} (hx : x ∈ s) (v : E) : 0 ≤ hessian f x v v := by
  let g : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x (x + v)
  let D := g ⁻¹' s
  have hD : IsOpen D := ho.preimage AffineMap.lineMap_continuous
  have hzero : (0 : ℝ) ∈ D := by simpa [D, g] using hx
  have hline : ConvexOn ℝ D (f ∘ g) := hc.comp_affineMap g
  have hd (t : ℝ) (ht : t ∈ D) : ContDiffAt ℝ 2 f (g t) :=
    hf.contDiffAt (ho.mem_nhds ht)
  have hder (t : ℝ) (ht : t ∈ D) :
      HasDerivAt (f ∘ g) (fderiv ℝ f (g t) v) t := by
    simpa [g, Function.comp_def] using
      hasDerivAt_line ((hd t ht).differentiableAt (by norm_num))
  have hm : MonotoneOn (fun t => fderiv ℝ f (g t) v) D := by
    intro a ha b hb hab
    change fderiv ℝ f (g a) v ≤ fderiv ℝ f (g b) v
    rw [← (hder a ha).deriv, ← (hder b hb).deriv]
    exact hline.monotoneOn_deriv (fun t ht => (hder t ht).differentiableAt) ha hb hab
  have hdd : HasDerivAt (fun t => fderiv ℝ f (g t) v) (hessian f x v v) 0 := by
    simpa [g] using hasDerivAt_line_fderiv (hd 0 hzero)
  have hn := hm.derivWithin_nonneg (x := (0 : ℝ))
  rw [derivWithin_of_isOpen hD hzero, hdd.deriv] at hn
  exact hn

/-- ANNS strict convexity: every local C2 perturbation can be subtracted with a positive coefficient.
This is not mathlib's `StrictConvexOn`, which uses strict inequalities between distinct points. -/
def StrictlyConvexAt (f : E → ℝ) (x : E) : Prop :=
  ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x →
    ∃ U ∈ 𝓝 x, ∃ ε : ℝ, 0 < ε ∧ ConvexOn ℝ U (fun y => f y - ε * φ y)

/-- On an open domain, the neighborhoods can be chosen open and contained in that domain. -/
theorem strictlyConvexAt_iff_on_open {f : E → ℝ} {x : E} {Ω : Set E}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) :
    StrictlyConvexAt f x ↔ ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x →
      ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
        ∃ ε : ℝ, 0 < ε ∧ ConvexOn ℝ U (fun y => f y - ε * φ y) := by
  constructor
  · intro hs φ hφ
    obtain ⟨U, hU, ε, hε, hc⟩ := hs φ hφ
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (hΩ.mem_nhds hx))
    exact ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      fun _ hy => (hball hy).2, ε, hε,
      hc.subset (fun _ hy => (hball hy).1) (convex_ball x r)⟩
  · intro hs φ hφ
    obtain ⟨U, ho, hu, _, ε, hε, hc⟩ := hs φ hφ
    exact ⟨U, ho.mem_nhds hu, ε, hε, hc⟩

theorem continuousAt_hessian {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (hessian f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt

theorem hessian_sub_smul {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (c : ℝ) :
    hessian (fun y => f y - c * g y) x = hessian f x - c • hessian g x := by
  have he : fderiv ℝ (fun y => f y - c * g y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y - c • fderiv ℝ g y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hfy hgy
    exact ((hfy.differentiableAt (by norm_num)).hasFDerivAt.sub
      ((hgy.differentiableAt (by norm_num)).hasFDerivAt.const_smul c)).fderiv
  unfold hessian
  rw [he.fderiv_eq]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt).sub
    (((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt).const_smul c)).fderiv

/-- Positive definiteness for a continuous bilinear form, without a choice of basis. -/
def Positive (B : E →L[ℝ] E →L[ℝ] ℝ) : Prop := ∀ v : E, v ≠ 0 → 0 < B v v

theorem bilinear_smul (B : E →L[ℝ] E →L[ℝ] ℝ) (r : ℝ) (v : E) :
    B (r • v) (r • v) = r ^ 2 * B v v := by
  simp [map_smul, smul_eq_mul, pow_two, mul_assoc]

theorem positive_of_on_sphere (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ v ∈ Metric.sphere (0 : E) 1, 0 < B v v) : Positive B := by
  intro v hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : (‖v‖⁻¹ : ℝ) • v ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, hvpos.ne']
  have hp := hB _ hw
  rw [bilinear_smul] at hp
  exact (mul_pos_iff_of_pos_left (sq_pos_of_pos (inv_pos.mpr hvpos))).mp hp

theorem isOpen_positive [FiniteDimensional ℝ E] :
    IsOpen {B : E →L[ℝ] E →L[ℝ] ℝ | Positive B} := by
  apply isOpen_iff_mem_nhds.mpr
  intro B hB
  have hc : Continuous (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × E => p.1 p.2 p.2) := by fun_prop
  have he : ∀ᶠ A in 𝓝 B, ∀ v ∈ Metric.sphere (0 : E) 1, 0 < A v v := by
    apply (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hvnorm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
    have hvzero : v ≠ 0 := by intro hz; simp [hz] at hvnorm
    exact (isOpen_lt continuous_const hc).mem_nhds (hB v hvzero)
  filter_upwards [he] with A hA
  exact positive_of_on_sphere A hA

theorem strictlyConvexAt_of_positive_hessian [FiniteDimensional ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hpos : Positive (hessian f x)) :
    StrictlyConvexAt f x := by
  intro φ hφ
  have he : ∀ᶠ p : E × ℝ in 𝓝 (x, 0), ∀ v ∈ Metric.sphere (0 : E) 1,
      0 < hessian f p.1 v v - p.2 * hessian φ p.1 v v := by
    apply (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hvzero : v ≠ 0 := by intro hz; simp [hz] at hv
    have hcf : ContinuousAt (fun q : (E × ℝ) × E => hessian f q.1.1) ((x, 0), v) :=
      ContinuousAt.comp (f := fun q : (E × ℝ) × E => q.1.1) (x := ((x, 0), v))
        (continuousAt_hessian hf) (continuousAt_fst.fst)
    have hcg : ContinuousAt (fun q : (E × ℝ) × E => hessian φ q.1.1) ((x, 0), v) :=
      ContinuousAt.comp (f := fun q : (E × ℝ) × E => q.1.1) (x := ((x, 0), v))
        (continuousAt_hessian hφ) (continuousAt_fst.fst)
    have hc : ContinuousAt (fun q : (E × ℝ) × E =>
        hessian f q.1.1 q.2 q.2 - q.1.2 * hessian φ q.1.1 q.2 q.2) ((x, 0), v) :=
      ((hcf.clm_apply continuousAt_snd).clm_apply continuousAt_snd).sub
        (continuousAt_fst.snd.mul ((hcg.clm_apply continuousAt_snd).clm_apply continuousAt_snd))
    exact hc.eventually (Ioi_mem_nhds (by simpa using hpos v hvzero))
  have hM : ∀ᶠ p : E × ℝ in 𝓝 (x, 0), Positive (hessian f p.1 - p.2 • hessian φ p.1) := by
    filter_upwards [he] with p hp
    apply positive_of_on_sphere
    intro v hv
    simpa only [sub_apply, smul_apply, smul_eq_mul] using hp v hv
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hM
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp hV
  have hepsV : δ / 2 ∈ V := hδV (by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith)
  obtain ⟨K, hK, hfK⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨L, hL, hφL⟩ := hφ.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hU hK) hL)
  have hfb : ContDiffOn ℝ 2 f (Metric.ball x r) := hfK.mono (fun _ hy => (hball hy).1.2)
  have hφb : ContDiffOn ℝ 2 φ (Metric.ball x r) := hφL.mono (fun _ hy => (hball hy).2)
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, δ / 2, half_pos hδ, ?_⟩
  apply convexOn_of_hessian_nonneg (convex_ball x r) Metric.isOpen_ball
    (hfb.sub (contDiffOn_const.mul hφb))
  intro y hy v
  rw [hessian_sub_smul (hfb.contDiffAt (Metric.isOpen_ball.mem_nhds hy))
    (hφb.contDiffAt (Metric.isOpen_ball.mem_nhds hy))]
  by_cases hv : v = 0
  · simp [hv]
  · exact (hUV (show (y, δ / 2) ∈ U ×ˢ V from ⟨(hball hy).1.1, hepsV⟩) v hv).le

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem hessian_norm_sq_apply (x v : H) :
    hessian (fun y : H => ‖y‖ ^ 2) x v v = 2 * ‖v‖ ^ 2 := by
  unfold hessian
  rw [fderiv_norm_sq, two_smul]
  change (fderiv ℝ (fun y : H => innerSL ℝ y + innerSL ℝ y) x) v v = _
  have hd := ((innerSL ℝ (E := H)).hasFDerivAt.add (innerSL ℝ (E := H)).hasFDerivAt).fderiv (x := x)
  change fderiv ℝ (fun y : H => innerSL ℝ y + innerSL ℝ y) x = _ at hd
  rw [hd]
  change ⟪v, v⟫_ℝ + ⟪v, v⟫_ℝ = 2 * ‖v‖ ^ 2
  simp [two_mul]

theorem positive_hessian_of_strictlyConvexAt {f : H → ℝ} {x : H}
    (hf : ContDiffAt ℝ 2 f x) (hs : StrictlyConvexAt f x) : Positive (hessian f x) := by
  have hφ : ContDiff ℝ 2 (fun y : H => ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  obtain ⟨U, hU, ε, hε, hc⟩ := hs (fun y : H => ‖y‖ ^ 2) hφ.contDiffAt
  obtain ⟨K, hK, hfK⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hK)
  have hfb : ContDiffOn ℝ 2 f (Metric.ball x r) := hfK.mono (fun _ hy => (hball hy).2)
  have hconv : ConvexOn ℝ (Metric.ball x r) (fun y => f y - ε * ‖y‖ ^ 2) :=
    hc.subset (fun _ hy => (hball hy).1) (convex_ball x r)
  intro v hv
  have hn := hessian_nonneg_of_convexOn Metric.isOpen_ball
    (hfb.sub (contDiffOn_const.mul hφ.contDiffOn)) hconv (Metric.mem_ball_self hr) v
  rw [hessian_sub_smul hf hφ.contDiffAt] at hn
  simp only [sub_apply, smul_apply, smul_eq_mul, hessian_norm_sq_apply] at hn
  have hp : 0 < ε * (2 * ‖v‖ ^ 2) :=
    mul_pos hε (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  linarith

theorem strictlyConvexAt_iff_positive_hessian [FiniteDimensional ℝ H]
    {f : H → ℝ} {x : H} (hf : ContDiffAt ℝ 2 f x) :
    StrictlyConvexAt f x ↔ Positive (hessian f x) :=
  ⟨positive_hessian_of_strictlyConvexAt hf, strictlyConvexAt_of_positive_hessian hf⟩

end InnerProduct

/-- In one real variable the bilinear Hessian agrees with the second derivative. -/
theorem hessian_real_apply {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) (v : ℝ) :
    hessian f x v v = v ^ 2 * deriv (deriv f) x := by
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt).clm_apply
    (hasDerivAt_const x (1 : ℝ))
  have he : deriv (deriv f) x = hessian f x 1 1 := by
    simpa [hessian, fderiv_apply_one_eq_deriv] using hd.deriv
  rw [he]
  simpa using bilinear_smul (hessian f x) v (1 : ℝ)

theorem strictlyConvexAt_of_deriv2_pos {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hd : 0 < deriv (deriv f) x) : StrictlyConvexAt f x := by
  apply strictlyConvexAt_of_positive_hessian hf
  intro v hv
  rw [hessian_real_apply hf]
  exact mul_pos (sq_pos_of_ne_zero hv) hd

set_option maxHeartbeats 600000 in
/-- Directional second derivatives recover the quadratic form of the Hessian. -/
theorem hessian_eq_deriv2_line {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    hessian f x v v = deriv (deriv (fun t : ℝ => f (x + t • v))) 0 := by
  have hcurve (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • v) v t := by
    have hh := (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)
    change HasDerivAt (fun t : ℝ => x + t • v) (0 + (1 : ℝ) • v) t at hh
    simpa only [one_smul, zero_add] using hh
  have he : deriv (fun t : ℝ => f (x + t • v)) =
      (fun t => fderiv ℝ f (x + t • v) v) := by
    funext t
    exact ((hf.differentiable (by norm_num) (x + t • v)).hasFDerivAt.comp_hasDerivAt t (hcurve t)).deriv
  rw [he]
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (x + (0 : ℝ) • v) :=
    (hf.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hd := ((hdf.hasFDerivAt.comp_hasDerivAt 0 (hcurve 0)).clm_apply (hasDerivAt_const 0 v)).deriv
  simpa only [hessian, Function.comp_def, zero_smul, add_zero, map_zero, zero_add] using hd.symm

end ANNS.Convexity

namespace ANNS.ChapterI

/-- ANNS Proposition I.4.7(i), in the bilinear representation of the Hessian. -/
theorem proposition_4_7_i {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω) :
    ConvexOn ℝ Ω f ↔ ∀ x ∈ Ω, ∀ v : E, 0 ≤ Convexity.hessian f x v v :=
  ⟨fun h _ hx v => Convexity.hessian_nonneg_of_convexOn hΩ hf h hx v,
    Convexity.convexOn_of_hessian_nonneg hc hΩ hf⟩

/-- ANNS Proposition I.4.7(ii), using the source's local C2-perturbation definition.
Finite-dimensional real inner product spaces include the Euclidean coordinate spaces in ANNS. -/
theorem proposition_4_7_ii {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) {x : E} (hx : x ∈ Ω) :
    Convexity.StrictlyConvexAt f x ↔ Convexity.Positive (Convexity.hessian f x) :=
  Convexity.strictlyConvexAt_iff_positive_hessian (hf.contDiffAt (hΩ.mem_nhds hx))

end ANNS.ChapterI
