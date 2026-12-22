module

public import ANNS.ChapterIII.OhsawaTracePatching

/-! # ANNS III.2.192, (226). The logarithmic boundary profile and radial length control. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}

def Thin (t : ℝ) : Prop := t < 0 ∧ Real.log (-t) < -4

def profile (t : ℝ) : ℝ := 1 / Real.log (-t)
def alpha (t : ℝ) : ℝ := -1 / (t * Real.log (-t)^2)
def beta (t : ℝ) : ℝ := (1 + 2 / Real.log (-t)) / (t * Real.log (-t))^2
def height (t : ℝ) : ℝ := Real.log (-Real.log (-t)) / 4

theorem Thin.negative (h : Thin t) : Real.log (-t) < 0 := by linarith [h.2]
theorem Thin.ne (h : Thin t) : Real.log (-t) ≠ 0 := h.negative.ne

theorem log_smooth (p : t < 0) : ContDiffAt ℝ ∞ (fun y : ℝ => Real.log (-y)) t :=
  contDiffAt_id.neg.log (neg_ne_zero.mpr p.ne)

theorem profile_smooth (h : Thin t) : ContDiffAt ℝ ∞ profile t :=
  contDiffAt_const.div (log_smooth h.1) h.ne

theorem height_smooth (h : Thin t) : ContDiffAt ℝ ∞ height t :=
  ((log_smooth h.1).neg.log (neg_ne_zero.mpr h.ne)).div_const _

theorem log_diff (p : t < 0) :
    HasDerivAt (fun y : ℝ => Real.log (-y)) (1/t) t := by
  simpa only [Pi.neg_apply,neg_div_neg_eq] using (hasDerivAt_id' t).neg.log (neg_ne_zero.mpr p.ne)

theorem height_diff (h : Thin t) :
    HasDerivAt height (1/(4*t*Real.log (-t))) t := by
  have d := ((log_diff h.1).neg.log (neg_ne_zero.mpr h.ne)).div_const 4
  convert d using 1
  all_goals try rfl
  simp only [Pi.neg_apply,neg_div_neg_eq]
  ring

theorem profile_diff (h : Thin t) : HasDerivAt profile (alpha t) t := by
  have d := (hasDerivAt_const t (1:ℝ)).div (log_diff h.1) h.ne
  convert d using 1
  all_goals try rfl
  unfold alpha
  ring

theorem alpha_diff (h : Thin t) : HasDerivAt alpha (beta t) t := by
  have u := h.1.ne
  have w := h.ne
  have d := (hasDerivAt_const t (-1:ℝ)).div ((hasDerivAt_id' t).mul
    ((log_diff h.1).pow 2)) (mul_ne_zero u (pow_ne_zero _ w))
  convert d using 1
  all_goals try rfl
  unfold beta
  simp only [Pi.mul_apply,Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  field_simp
  ring

theorem thin_near (h : Thin t) : ∀ᶠ y in 𝓝 t, Thin y :=
  (gt_mem_nhds h.1).and ((log_smooth h.1).continuousAt.eventually (gt_mem_nhds h.2))

theorem profile_second (h : Thin t) : deriv (deriv profile) t = beta t := by
  have e : deriv profile =ᶠ[𝓝 t] alpha :=
    (thin_near h).mono fun _ hy => (profile_diff hy).deriv
  exact e.deriv_eq.trans (alpha_diff h).deriv

end ANNS.ChapterIII.Ohsawa.Hartogs


