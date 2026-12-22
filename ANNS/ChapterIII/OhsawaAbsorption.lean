module

public import ANNS.ChapterIII.OhsawaQuad
public import ANNS.ChapterIII.ExhaustionSquare

/-! # ANNS III.2.192. Absorption of the first-order loss and the normal term of (227). -/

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

theorem absorb {s u : ℝ} (h : Thin t) (p : 0 ≤ c)
    (e : -c * (-t + u) ≤ s) :
    -(c + c^2) + 4 * deriv height t ^ 2 * u^2 ≤ alpha t * s + beta t * u^2 := by
  have m := mul_le_mul_of_nonneg_left e (alpha_pos h).le
  have b := mul_le_mul_of_nonneg_right (beta_lower h) (sq_nonneg u)
  have d := mul_le_mul_of_nonneg_left (alpha_delta h) p
  linarith only [m,b,d,sq_nonneg (alpha t * u - c),sq_nonneg (alpha t * u),sq_nonneg c]

theorem radial (d : ContDiffAt ℝ 2 f z) (h : Thin (f z)) (v : H n) :
    (fderiv ℝ (height ∘ f) z v)^2 ≤ 4 * deriv height (f z)^2 * ‖del f z v‖^2 := by
  have k := d.differentiableAt (by simp)
  have e := del_bound k v
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at e
  rw [fderiv_comp z (height_diff h).differentiableAt k,ContinuousLinearMap.comp_apply,
    show ∀ t : ℝ, fderiv ℝ height (f z) t = t * deriv height (f z) from fun t => by
      calc
        _ = fderiv ℝ height (f z) (t • (1:ℝ)) := by rw [smul_eq_mul,mul_one]
        _ = _ := by rw [map_smul,smul_eq_mul]; rfl
    ,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (deriv height (f z)))]

theorem estimate_227 (d : ContDiffAt ℝ 2 f z) (h : Thin (f z))
    (p : 0 ≤ c) (l : 1 ≤ a * Q G v)
    (e : -c * (-f z + ‖del f z v‖) ≤ Q (Strict.matrix f z) v) :
    -((c + c^2)*a) * Q G v + 4 * deriv height (f z)^2 * ‖del f z v‖^2 ≤
      Q (Strict.matrix (profile ∘ f) z) v := by
  rw [Q_226 d h]
  refine le_trans (add_le_add_left ?_ _) (absorb h p e)
  linarith only [mul_le_mul_of_nonneg_left l (show 0 ≤ c+c^2 by positivity)]

end ANNS.ChapterIII.Ohsawa.Hartogs


