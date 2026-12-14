module

public import ANNS.ChapterI.ParametrizedFormCurrents
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # The standard Euclidean simplex and its actual integration current, toward I.8.20 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff

namespace ANNS.SimplexCurrents
open ExteriorPairing

def simplex (m : ℕ) : Set (Fin m → ℝ) := {x | (∀ i,0 ≤ x i) ∧ ∑ i,x i ≤ 1}

theorem simplex_isClosed (m : ℕ) : IsClosed (simplex m) := by
  have h₀ : IsClosed {x : Fin m → ℝ | ∀ i,0 ≤ x i} :=
    by simpa only [ofPred_forall] using
      isClosed_iInter (fun i : Fin m ↦ isClosed_le continuous_const (continuous_apply i))
  have hc : Continuous (fun x : Fin m → ℝ ↦ ∑ i,x i) := by fun_prop
  have h₁ : IsClosed {x : Fin m → ℝ | ∑ i,x i ≤ 1} := isClosed_le hc continuous_const
  exact h₀.inter h₁

theorem simplex_subset_cube (m : ℕ) : simplex m ⊆ Icc (0 : Fin m → ℝ) 1 := by
  intro x hx
  refine ⟨hx.1,fun i ↦ ?_⟩
  exact (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2

theorem simplex_isCompact (m : ℕ) : IsCompact (simplex m) :=
  isCompact_Icc.of_isClosed_subset (simplex_isClosed m) (simplex_subset_cube m)

def domain (m : ℕ) : Compacts (Fin m → ℝ) := ⟨simplex m,simplex_isCompact m⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- An actual smooth parametrized simplex with target a real vector space. -/
def current (σ : (Fin m → ℝ) → E) (hσ : ContDiff ℝ 1 σ) :
    StrongDual ℂ (TestFunction (⊤ : Opens E) (Form E ℂ (Fin m)) ⊤) :=
  ParametrizedForms.current σ hσ (Pi.basisFun ℝ (Fin m)) volume (domain m)

theorem current_apply (σ : (Fin m → ℝ) → E) (hσ : ContDiff ℝ 1 σ)
    (η : TestFunction (⊤ : Opens E) (Form E ℂ (Fin m)) ⊤) :
    current σ hσ η = ∫ x in simplex m,
      η (σ x) (fun i ↦ fderiv ℝ σ x (Pi.single i 1)) := by
  change (∫ x in simplex m,η (σ x) (fun i ↦ fderiv ℝ σ x (Pi.basisFun ℝ (Fin m) i))) = _
  simp only [Pi.basisFun_apply]

theorem current_vanishes_off_image (σ : (Fin m → ℝ) → E) (hσ : ContDiff ℝ 1 σ)
    (η : TestFunction (⊤ : Opens E) (Form E ℂ (Fin m)) ⊤)
    (hη : ∀ y ∈ σ '' simplex m,η y=0) : current σ hσ η=0 :=
  ParametrizedForms.current_vanishes_off_image σ hσ (Pi.basisFun ℝ (Fin m)) volume (domain m) η hη

theorem image_compact (σ : (Fin m → ℝ) → E) (hσ : ContDiff ℝ 1 σ) :
    IsCompact (σ '' simplex m) := (simplex_isCompact m).image hσ.continuous

/-- Simplexes equipped with a smooth extension to their Euclidean parameter space. -/
def SmoothSimplex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :=
  {σ : (Fin m → ℝ) → E // ContDiff ℝ ∞ σ}

def chainCurrent : (SmoothSimplex E m →₀ ℂ) →ₗ[ℂ]
    StrongDual ℂ (TestFunction (⊤ : Opens E) (Form E ℂ (Fin m)) ⊤) :=
  Finsupp.linearCombination ℂ (fun σ ↦ current σ.val (σ.property.of_le (by simp)))

theorem chainCurrent_single (σ : SmoothSimplex E m) (c : ℂ) :
    chainCurrent (Finsupp.single σ c) = c • current σ.val (σ.property.of_le (by simp)) := by
  simp [chainCurrent]

end ANNS.SimplexCurrents
