module

public import ANNS.ChapterI.CoordinateLeviCivita
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # I.8.3–6. The derivative law for a metric change and the spray transformation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.NormalGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


namespace MetricData

structure IsChange (m n : MetricData E) (e : E → E) (x : E) : Prop where
  source : x ∈ m.domain
  target : e x ∈ n.domain
  smooth : ContDiffAt ℝ ∞ e x
  onto : Surjective (fderiv ℝ e x)
  law : ∀ᶠ y in 𝓝 x, ∀ u v : E, m.g y u v=n.g (e y) (fderiv ℝ e y u) (fderiv ℝ e y v)

variable {m n : MetricData E} {e : E → E} {x : E}

theorem linear_velocity {c : ℝ → E} {v : E} {t : ℝ} (he : ContDiffAt ℝ ∞ e (c t))
    (hc : HasDerivAt c v t) (w : E) :
    HasDerivAt (fun a ↦ fderiv ℝ e (c a) w) (fderiv ℝ (fderiv ℝ e) (c t) v w) t := by
  have hd := ((he.fderiv_right (m:=∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hc
  simpa only [map_zero,add_zero,comp_apply] using hd.clm_apply (hasDerivAt_const t w)

theorem IsChange.derivative (H : IsChange m n e x) (u v w : E) :
    fderiv ℝ m.g x u v w =
      fderiv ℝ n.g (e x) (fderiv ℝ e x u) (fderiv ℝ e x v) (fderiv ℝ e x w) +
      n.g (e x) (fderiv ℝ (fderiv ℝ e) x u v) (fderiv ℝ e x w) +
      n.g (e x) (fderiv ℝ e x v) (fderiv ℝ (fderiv ℝ e) x u w) := by
  let c (t : ℝ) := x + t • u
  have h0 : c 0=x := by simp [c]
  have hc : HasDerivAt c u 0 := line_deriv x u
  have he : ContDiffAt ℝ ∞ e (c 0) := h0.symm ▸ H.smooth
  have ht := (he.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc
  have hh := derivative_pair (m:=n) (c:=e ∘ c)
    (by rw [comp_apply,h0];exact H.target) ht (linear_velocity he hc v) (linear_velocity he hc w)
  simp only [comp_apply,h0] at hh
  apply (derivative_constant H.source u v w).unique
  apply hh.congr_of_eventuallyEq
  have ht' : Tendsto c (𝓝 0) (𝓝 x) := by rw [← h0];exact hc.continuousAt
  filter_upwards [ht'.eventually H.law] with t hy
  exact hy v w

variable [FiniteDimensional ℝ E]

theorem IsChange.acceleration (H : IsChange m n e x) (v : E) :
    fderiv ℝ (fderiv ℝ e) x v v + fderiv ℝ e x (m.spray.accel x v) =
      n.spray.accel (e x) (fderiv ℝ e x v) := by
  let D := fderiv ℝ e x
  let B := fderiv ℝ (fderiv ℝ e) x
  have hs : ∀ u w, B u w=B w u := H.smooth.isSymmSndFDerivAt (by simp)
  change B v v + D (-m.gamma x v v) = -n.gamma (e x) (D v) (D v)
  apply eq_of_metric H.target
  intro y
  obtain ⟨w,rfl⟩ := H.onto y
  change n.g (e x) _ (D w)=n.g (e x) _ (D w)
  rw [map_neg,map_add (n.g (e x)),map_neg (n.g (e x)),map_neg (n.g (e x)),add_apply,
    neg_apply,neg_apply,← H.law.self_of_nhds (m.gamma x v v) w]
  rw [m.gamma_koszul H.source,n.gamma_koszul H.target,H.derivative,H.derivative]
  dsimp only [D,B] at *
  rw [hs w v,n.symmetric _ H.target (fderiv ℝ (fderiv ℝ e) x v w) (fderiv ℝ e x v)]
  ring

end MetricData

end ANNS.NormalGeometry
