module

public import ANNS.ChapterIII.GraphEquation
public import ANNS.ChapterIII.EuclideanOrder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # ANNS III.1.14. Exact Euclidean order of the error in (103) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {m : ℕ} {ρ : H (m+1) → ℝ} {x : H (m+1)} {M : Set (H (m+1))} {r : Fin m → ℝ}

open Jet NormalCoordinates

def sizeSq (u : Base m) := (∑ i : Fin m, ‖u.1 i‖ ^ 2) + |u.2| ^ 2

theorem norm_le_size (u : Base m) : ‖u‖ ^ 2 ≤ sizeSq u := by
  rw [Prod.norm_def,Real.norm_eq_abs]
  change max _ _ ^ 2 ≤ radiusSq u.1 + |u.2| ^ 2
  have h := (radius_bounds u.1).1
  rcases max_choice ‖u.1‖ |u.2| with he | he <;> rw [he] <;>
    nlinarith [sq_nonneg ‖u.1‖,sq_nonneg |u.2|]

theorem norm_cube_le_size (u : Base m) : ‖u‖ ^ 3 ≤ sizeSq u ^ (3/2:ℝ) := by
  calc
    ‖u‖ ^ 3 = (‖u‖ ^ 2) ^ (3/2:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg u)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _) (norm_le_size u) (by norm_num)

theorem size_bounds :
    ((fun u : Base m ↦ ‖u‖ ^ 2) =O[𝓝 0] sizeSq) ∧
    ((fun u : Base m ↦ ‖u‖ ^ 3) =O[𝓝 0] fun u ↦ sizeSq u ^ (3/2:ℝ)) := by
  constructor
  · refine isBigO_iff.mpr ⟨1,Eventually.of_forall fun u ↦ ?_⟩
    rw [norm_pow,norm_norm,one_mul]
    exact (norm_le_size u).trans (le_abs_self _)
  · refine isBigO_iff.mpr ⟨1,Eventually.of_forall fun u ↦ ?_⟩
    rw [norm_pow,norm_norm,one_mul]
    exact (norm_cube_le_size u).trans (le_abs_self _)

/-- Includes the cubic estimate and regularity for the very same function. -/
structure Formula103 (M : Set (H (m+1))) (ρ : H (m+1) → ℝ) (x : H (m+1)) (r : Fin m → ℝ)
    (F : H (m+1) → H (m+1)) (R : Base m → ℝ) : Prop where
  graph : ∀ᶠ w in 𝓝 0, F w ∈ M ↔ height m w = model r (base m w) + R (base m w)
  smooth : ContDiffAt ℝ 2 R 0
  vanishes : R 0 = 0 ∧ fderiv ℝ R 0 = 0 ∧ fderiv ℝ (fderiv ℝ R) 0 = 0
  remainder : R =o[𝓝 0] sizeSq
  cubic : ContDiffAt ℝ 3 ρ x → ContDiffAt ℝ 3 R 0 ∧
    R =O[𝓝 0] fun u ↦ sizeSq u ^ (3/2:ℝ)

namespace Adapted

variable (A : Adapted ρ x r)

theorem graph_solution (hr : Defines M 2 ρ x) :
    ∃ K, Graph A.equation K ∧ ContDiffAt ℝ 2 K 0 ∧ (ContDiffAt ℝ 3 ρ x → ContDiffAt ℝ 3 K 0) := by
  have hd : ContDiffAt ℝ 2 ρ x := Filter.Eventually.self_of_nhds hr.regularity
  have h := A.equation_deriv hd
  by_cases h₃ : ContDiffAt ℝ 3 ρ x
  · obtain ⟨K,hk,hg⟩ := implicit_graph (by norm_num) (A.equation_smooth h₃) (A.equation_zero hr.zero) h
    exact ⟨K,hg,hk.of_le (by norm_num),fun _ ↦ hk⟩
  · obtain ⟨K,hk,hg⟩ := implicit_graph (by norm_num) (A.equation_smooth hd) (A.equation_zero hr.zero) h
    exact ⟨K,hg,hk,fun hh ↦ (h₃ hh).elim⟩

theorem formula_103 (hr : Defines M 2 ρ x) : ∃ R, Formula103 M ρ x r A.chart R := by
  obtain ⟨K,hg,hk,hk₃⟩ := A.graph_solution hr
  obtain ⟨h₀,h₁,h₂⟩ := A.graph_jet hg (Filter.Eventually.self_of_nhds hr.regularity) hk
  have hs : ContDiffAt ℝ 2 (K-model r) 0 := hk.sub (model_smooth r).contDiffAt
  refine ⟨_,A.graph_iff hg hr,hs,⟨h₀,h₁,sndD_zero_of_diag hs h₂⟩,
    (quadratic_remainder hs h₀ h₁ h₂).trans_isBigO size_bounds.1,?_⟩
  intro h
  have hc : ContDiffAt ℝ 3 (K-model r) 0 := (hk₃ h).sub (model_smooth r).contDiffAt
  exact ⟨hc,(cubic_remainder hc h₀ h₁ h₂).trans size_bounds.2⟩

end Adapted

end ANNS.ChapterIII.Hypersurface
