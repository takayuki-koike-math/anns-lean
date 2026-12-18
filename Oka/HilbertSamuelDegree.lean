module

public import Oka.HilbertSamuelDimension

/-! Dimension including bottom off the support and positivity exactly for nonzero modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {R V W U T : Type} [CommRing R] [Module ℂ R]
variable [AddCommGroup V] [Module R V] [Module ℂ V] [IsScalarTower ℂ R V]
variable [AddCommGroup W] [Module R W] [Module ℂ W] [IsScalarTower ℂ R W]
variable [AddCommGroup U] [Module R U] [Module ℂ U] [IsScalarTower ℂ R U]
variable [AddCommGroup T] [Module R T] [Module ℂ T] [IsScalarTower ℂ R T]
variable {I J : Ideal R} {d k n : ℕ}
variable [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R V]

open IsLocalRing
open scoped ENat

def dimension (b : ℕ → ℕ) : WithBot ℕ∞ :=
  WithBot.map (fun n : ℕ => (n : ℕ∞)) (poly b).degree

theorem dimension_of_ne {b : ℕ → ℕ} (l : poly b ≠ 0) :
    dimension b = ((poly b).natDegree : WithBot ℕ∞) := by
  rw [dimension,Polynomial.degree_eq_natDegree l]
  rfl

theorem dimension_of_zero {b : ℕ → ℕ} (l : poly b = 0) : dimension b = ⊥ := by
  rw [dimension,l,Polynomial.degree_zero,WithBot.map_bot]

omit [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R V] in
theorem poly_zero [Subsingleton V] (I : Ideal R) : poly (numbers I V) = 0 := by
  apply Law.eq
  apply Eventually.of_forall
  intro n
  rw [Polynomial.eval_zero,numbers,Module.finrank_zero_of_subsingleton,Nat.cast_zero]

theorem multiplicity_pos_iff (h : FiniteBlocks I V) (e : I ≠ ⊤) :
    0 < multiplicity (numbers I V) ↔ Nontrivial V := by
  refine ⟨fun t => ?_,fun _ => multiplicity_positive h e⟩
  by_contra! k
  have a := (numbers_law h (IsNoetherian.noetherian _)).formula
  rw [poly_zero,Polynomial.leadingCoeff_zero,zero_mul] at a
  exact t.ne' (Nat.cast_eq_zero.mp a)

variable [IsScalarTower ℂ R R]

theorem dimension_eq (h : FiniteBlocks (maximalIdeal R) R)
    (t : FiniteBlocks (maximalIdeal R) V) :
    dimension (numbers (maximalIdeal R) V) = Module.supportDim R V := by
  cases subsingleton_or_nontrivial V with
  | inl _ => rw [dimension_of_zero (poly_zero _),Module.supportDim_eq_bot_of_subsingleton]
  | inr _ =>
    rw [dimension_of_ne (poly_nonzero t (maximalIdeal.isMaximal R).ne_top),degree_dimension h t]

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem ring_blocks (h : ∀ n : ℕ, FiniteDimensional ℂ (JetLength.scalars (I ^ n))) :
    FiniteBlocks I R := by
  intro n
  unfold Block adic
  rw [Ideal.smul_eq_mul,Ideal.mul_top]
  exact h _
end Oka.Grauert.HilbertSamuel
