module

public import ANNS.ChapterIII.OhsawaMetricChoice

/-! # ANNS III.2.192. Locating a large eigenvalue on the actual support of a test vector. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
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
open Nemirovski
variable {Ω : Opens X} {ρ σ : X → ℝ} {y : X} {a : OpenPartialHomeomorph X (H n)}
local notation "∂₀" Ω:arg => frontier (Ω : Set X)
open Atlas Atlas.Pure
variable {j : OpenPartialHomeomorph X (H n)}
open Serre
local notation "𝒪ₚ" b:arg Ω:arg => Atlas.open_pure b Ω
variable {τ : ℝ}
open scoped Bundle InnerProductSpace
set_option synthInstance.maxSize 65536
open Bidegree.FiberHodge
variable {m : Fundamental.Metric b} {D : H n →ₗ[ℂ] ℂ}

theorem Q_diag (γ : Fin n → ℝ) (v : H n) :
    Q (Bidegree.FiberHodge.diag γ) v = ∑ i, γ i * ‖v i‖^2 := by
  rw [Q,h_matrix,dotProduct,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Bidegree.FiberHodge.diag,Matrix.mulVec_diagonal,Pi.star_apply,Complex.star_def,
    mul_left_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul,Complex.ofReal_re]

theorem Q_one (v : H n) : Q 1 v = ∑ i, ‖v i‖^2 := by
  rw [Q,h_matrix,Matrix.one_mulVec,dotProduct,Complex.re_sum]
  simp only [Pi.star_apply,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

theorem frame_value (d : Coframe G M) (v : H n) :
    Q M (d.B *ᵥ v) = ∑ i, d.γ i * ‖v i‖^2 := by
  rw [← Q_pull,d.spectrum,Q_diag]

theorem unit_value (d : Coframe G M) (v : H n) :
    Q G (d.B *ᵥ v) = ∑ i, ‖v i‖^2 := by
  rw [← Q_pull,d.unit,Q_one]

theorem above_eigen (d : Coframe G M) (e : t * Q G v < Q M v) :
    ∃ i, t < d.γ i ∧ (d.B⁻¹ *ᵥ v) i ≠ 0 := by
  let u := d.B⁻¹ *ᵥ v
  have r : d.B *ᵥ u = v := by
    rw [show u = d.B⁻¹ *ᵥ v from rfl,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv d.B (isUnit_iff_ne_zero.mpr d.nonsingular),Matrix.one_mulVec]
  rw [← r,unit_value d,frame_value d,Finset.mul_sum] at e
  by_contra! h
  apply e.not_ge
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases l : t < d.γ i
  · have a : u i = 0 := h i l
    simp [a]
  exact mul_le_mul_of_nonneg_right (not_lt.mp l) (sq_nonneg _)

theorem lower_eigen (d : Coframe G M) (e : ∀ v, t * Q G v ≤ Q M v) (i : Fin n) :
    t ≤ d.γ i := by
  have l := e (d.B *ᵥ OneOne.e i)
  rw [← Q_pull,d.unit,Q,h_e,Matrix.one_apply_eq,Complex.one_re,mul_one,
    Q,d.entry,Complex.ofReal_re] at l
  exact l

end ANNS.ChapterIII.Ohsawa.Hartogs
