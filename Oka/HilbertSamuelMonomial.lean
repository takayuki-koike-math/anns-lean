module

public import Oka.HilbertSamuelTruncation

/-! Evaluating module monomials with generators of the ideal. Products act by translations on terms and shift the adic filtration. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
open Submodule
variable {d r n k : ℕ}
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
variable {I : Ideal R} {x : Fin d → R} {w : Fin r → V}

def value (x : Fin d → R) (a : Fin d → ℕ) : R := ∏ j, x j ^ a j

def column (x : Fin d → R) (w : Fin r → V) (t : Term d r) : V :=
  value x t.2 • w t.1

theorem homogeneous (l : Ideal.span (range x) = I) (a : Fin d → ℕ) :
    value x a ∈ I ^ ∑ i, a i := by
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Ideal.prod_mem_prod
  intro i _
  apply Ideal.pow_mem_pow
  rw [← l]
  exact Ideal.subset_span ⟨i,rfl⟩

theorem column_shift (x : Fin d → R) (w : Fin r → V) (a : Fin d → ℕ) (t : Term d r) :
    value x a • column x w t = column x w (shift a t) := by
  simp only [column,shift,value,Pi.add_apply,pow_add,Finset.prod_mul_distrib,mul_smul]
  exact smul_comm _ _ _

theorem value_one (x : Fin d → R) (i : Fin d) : value x (Pi.single i 1) = x i := by
  unfold value
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

variable [Module ℂ R] [Module ℂ V] [IsScalarTower ℂ R V]

def adic (I : Ideal R) (V : Type) [AddCommGroup V] [Module R V] [Module ℂ V]
    [IsScalarTower ℂ R V] (n : ℕ) : Submodule ℂ V :=
  (I ^ n • (⊤ : Submodule R V)).restrictScalars ℂ

def action (a : R) : V →ₗ[ℂ] V := (LinearMap.lsmul R V a).restrictScalars ℂ

theorem raise {a : R} (u : a ∈ I ^ k) (n : ℕ) :
    (adic I V n).map (action a) ≤ adic I V (n+k) := by
  rintro _ ⟨y,h,rfl⟩
  change a • y ∈ I ^ (n+k) • (⊤ : Submodule R V)
  rw [add_comm,pow_add,Submodule.mul_smul]
  exact smul_mem_smul u h

theorem translates (l : Ideal.span (range x) = I) (w : Fin r → V) :
    Translates (adic I V) (column x w) :=
  fun a => ⟨action (value x a),column_shift x w a,raise (homogeneous l a)⟩
end Oka.Grauert.HilbertSamuel
