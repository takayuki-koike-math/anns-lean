module

public import ANNS.ChapterIII.OhsawaLeviComposition

/-! # ANNS III.2.193(i). Exponential changes of the potential and positivity of the trace. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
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

def expFn (t s : ℝ) : ℝ := Real.exp (t*s)

theorem exp_smooth (t : ℝ) : ContDiff ℝ ∞ (expFn t) :=
  (contDiff_const.mul contDiff_id).exp

theorem exp_first (t : ℝ) : deriv (expFn t) = fun s => expFn t s * t := by
  funext s
  have h := (((hasDerivAt_id' s).const_mul t).exp).deriv
  rw [mul_one] at h
  exact h

theorem exp_second (t s : ℝ) :
    deriv (deriv (expFn t)) s = expFn t s * t * t := by
  have h := (((exp_smooth t).differentiable (by simp) s).hasDerivAt.mul_const t).deriv
  rw [exp_first] at h ⊢
  exact h

theorem real_post (d : A.RealCOn ∞ ψ univ) {u : ℝ → ℝ} (s : ContDiff ℝ ∞ u) :
    A.RealCOn ∞ (u ∘ ψ) univ := by
  intro x hx
  have e : ContDiffAt ℝ ∞ (ψ ∘ (A.chart x).e.symm) ((A.chart x).e x) := d x hx
  exact s.contDiffAt.comp _ e

theorem exp_pos_iff (d : A.RealCOn ∞ ψ univ) (p : 0 < t) (x : X) :
    0 < traceLevi g (expFn t ∘ ψ) x ↔ 0 < traceLevi g ψ x + t * firstTrace g x ψ := by
  rw [trace_comp g d ((exp_smooth t).contDiffAt.of_le (by simp)),exp_second,exp_first]
  have m : 0 < expFn t (ψ x) * t := mul_pos (Real.exp_pos _) p
  rw [show expFn t (ψ x) * t * t * firstTrace g x ψ =
    expFn t (ψ x) * t * (t * firstTrace g x ψ) by ring,← mul_add,mul_pos_iff_of_pos_left m]

theorem exp_cover (d : A.RealCOn ∞ ψ univ) (h : StationaryTrace g ψ) (x : X) :
    ∃ t : ℝ, 0 < t ∧ 0 < traceLevi g (expFn t ∘ ψ) x := by
  by_cases w : fderiv ℝ (ψ ∘ (b.coord x).symm) (b.coord x x) = 0
  · exact ⟨1,one_pos,(exp_pos_iff g d one_pos x).mpr
      (add_pos_of_pos_of_nonneg (h x w) (mul_nonneg zero_le_one (firstTrace_nonneg g x ψ)))⟩
  have e := firstTrace_pos g d w
  let r := (1 - traceLevi g ψ x) / firstTrace g x ψ
  have p : 0 < max r 1 := lt_max_of_lt_right one_pos
  refine ⟨max r 1,p,(exp_pos_iff g d p x).mpr ?_⟩
  have v : r * firstTrace g x ψ = 1 - traceLevi g ψ x := div_mul_cancel₀ _ e.ne'
  linarith [mul_le_mul_of_nonneg_right (le_max_left r 1) e.le]

end ANNS.ChapterIII.Ohsawa.Hartogs
