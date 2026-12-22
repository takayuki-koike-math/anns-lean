module

public import ANNS.ChapterIII.OhsawaProfileLimits

/-! # ANNS III.2.192. Real quadratic evaluations and Levi forms in arbitrary dimension. -/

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

def Q (G : OneOne.Mat n) (v : H n) := (OneOne.h G v v).re

theorem Q_add (G M : OneOne.Mat n) (v : H n) :
    Q (G + M) v = Q G v + Q M v := by
  simp only [Q,h_matrix,Matrix.add_mulVec,dotProduct_add,Complex.add_re]

theorem Q_sub (G M : OneOne.Mat n) (v : H n) :
    Q (G - M) v = Q G v - Q M v := by
  simp only [Q,h_matrix,Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re]

theorem Q_scale (t : ℝ) (G : OneOne.Mat n) (v : H n) :
    Q (t • G) v = t * Q G v := by
  simp only [Q,h_matrix,Matrix.smul_mulVec,dotProduct_smul,Complex.smul_re,smul_eq_mul]

theorem Q_smul (G : OneOne.Mat n) (v : H n) (t : ℂ) :
    Q G (t • v) = ‖t‖^2 * Q G v := by
  rw [Q,h_left,h_right,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.re_ofReal_mul,Q]

theorem Q_zero (G : OneOne.Mat n) : Q G 0 = 0 := by simp [Q,h_matrix]

theorem Q_pos (a : G.PosDef) (h : v ≠ 0) : 0 < Q G v :=
  (Complex.pos_iff.mp (h_positive a v h)).1

theorem Q_nonneg (a : G.PosSemidef) (v : H n) : 0 ≤ Q G v :=
  (Complex.nonneg_iff.mp (h_semidef a v)).1

theorem Q_pull (G : OneOne.Mat n) {m : ℕ} (B : Matrix (Fin n) (Fin m) ℂ) (v : H m) :
    Q (pull G B) v = Q G (B *ᵥ v) := congrArg Complex.re (h_pull _ _ _ _)

theorem Q_levi (d : ContDiffAt ℝ 2 f z) (v : H n) :
    Q (Strict.matrix f z) v = (Hypersurface.form f z v v).re := by
  rw [Q,Hypersurface.form,Levi.levi_matrix (Hypersurface.smooth_lift d)]

theorem Q_comp (d : ContDiffAt ℝ 2 f z) {w : ℝ → ℝ} (e : ContDiffAt ℝ 2 w (f z)) (v : H n) :
    Q (Strict.matrix (w ∘ f) z) v =
      deriv w (f z) * Q (Strict.matrix f z) v + deriv (deriv w) (f z) * ‖del f z v‖^2 := by
  rw [Q_levi (e.comp z d),chain_scalar d e,Q_levi d,Complex.add_re,Complex.smul_re,Complex.smul_re,
    Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rfl

theorem Q_226 (d : ContDiffAt ℝ 2 f z) (h : Thin (f z)) (v : H n) :
    Q (Strict.matrix (profile ∘ f) z) v =
      alpha (f z) * Q (Strict.matrix f z) v + beta (f z) * ‖del f z v‖^2 := by
  rw [Q_comp d ((profile_smooth h).of_le (by simp)),profile_second h,(profile_diff h).deriv]

end ANNS.ChapterIII.Ohsawa.Hartogs


