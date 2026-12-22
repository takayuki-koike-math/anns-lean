module

public import ANNS.ChapterIII.OhsawaLeviLoss

/-! # ANNS III.2.192. Intrinsic domination of the rank-one term and reduction to unit directions. -/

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
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {T : E → F} {L : E → ℝ} {w : E}

theorem del_comp_real {u : ℝ → ℝ} (d : DifferentiableAt ℝ f z) (e : DifferentiableAt ℝ u (f z))
    (v : H n) : del (u ∘ f) z v = Complex.ofReal (deriv u (f z)) * del f z v := by
  have k (t : ℝ) : fderiv ℝ u (f z) t = t * deriv u (f z) := by
    calc
      _ = fderiv ℝ u (f z) (t • (1:ℝ)) := by rw [smul_eq_mul,mul_one]
      _ = _ := by rw [map_smul,smul_eq_mul];rfl
  rw [partial_eq (e.comp z d),partial_eq d,fderiv_comp z e d]
  simp only [ContinuousLinearMap.comp_apply,k,Complex.ofReal_mul]
  ring

theorem del_height (d : ContDiffAt ℝ 2 f z) (h : Thin (f z)) (v : H n) :
    ‖del (height ∘ f) z v‖^2 = deriv height (f z)^2 * ‖del f z v‖^2 := by
  rw [del_comp_real (d.differentiableAt (by simp)) (height_diff h).differentiableAt,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

def Dominates (G M : OneOne.Mat n) (D : H n →ₗ[ℂ] ℂ) (c : ℝ) : Prop :=
  ∀ v, -c * Q G v + 4 * ‖D v‖^2 ≤ Q M v

theorem Dominates.mono {D : H n →ₗ[ℂ] ℂ} (h : Dominates G M D a)
    (p : G.PosDef) (e : a ≤ c) : Dominates G M D c := fun v =>
  (add_le_add (mul_le_mul_of_nonneg_right (neg_le_neg e) (Q_nonneg p.posSemidef v))
    (le_refl _)).trans (h v)

theorem dominates_unit {D : H n →ₗ[ℂ] ℂ}
    (h : ∀ v, ‖v‖ = 1 → -c * Q G v + 4 * ‖D v‖^2 ≤ Q M v) :
    Dominates G M D c := by
  intro v
  by_cases e : v = 0
  · simp [e,Q_zero]
  let u := (‖v‖:ℂ)⁻¹ • v
  have n : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,norm_inv,Complex.norm_real,norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  have eq : (‖v‖:ℂ) • u = v :=
    smul_inv_smul₀ (by exact_mod_cast norm_ne_zero_iff.mpr e) _
  rw [← eq,map_smul,norm_smul,mul_pow,Q_smul G u,Q_smul M u]
  linarith only [mul_le_mul_of_nonneg_left (h u n) (sq_nonneg ‖(‖v‖:ℂ)‖)]

end ANNS.ChapterIII.Ohsawa.Hartogs
