module

public import ANNS.ChapterIII.OhsawaFromBoundary

/-! # ANNS III.2.192. A normal and a Levi-positive direction, tested against any complex hyperplane. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2120000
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
variable {w : H n} {s : H 2}

def plane (v w : H n) (s : H 2) : H n := s 0 • v + s 1 • w

theorem plane_cont (v w : H n) : Continuous (plane v w) :=
  ((continuous_apply 0).smul continuous_const).add
    ((continuous_apply 1).smul continuous_const)

theorem plane_scale (v w : H n) (s : H 2) (t : ℂ) :
    plane v w (t • s) = t • plane v w s := by
  simp only [plane,Pi.smul_apply,smul_add,smul_smul,smul_eq_mul]

theorem plane_normal (d : D v = 0) (e : D w ≠ 0) (l : 0 < Q M v)
    (m : ‖s‖ = 1) : D (plane v w s) ≠ 0 ∨ 0 < Q M (plane v w s) := by
  by_cases i : s 1 = 0
  · have j : s 0 ≠ 0 := by
      intro h
      have r : s = 0 := by
        ext k : 1
        fin_cases k
        · exact h
        · exact i
      simp [r] at m
    right
    rw [plane,i,zero_smul,add_zero,Q_smul]
    exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr j)) l
  left
  rw [plane,map_add,map_smul,map_smul,d,smul_zero,zero_add,smul_eq_mul]
  exact mul_ne_zero i e

theorem plane_kernel (v w : H n) (F : H n →ₗ[ℂ] ℂ) :
    ∃ s : H 2, ‖s‖ = 1 ∧ F (plane v w s) = 0 := by
  have b : ∃ s : H 2, s ≠ 0 ∧ F (plane v w s) = 0 := by
    by_cases j : F w = 0
    · exact ⟨![0,1],fun e => one_ne_zero (congrFun e 1),by simp [plane,j]⟩
    exact ⟨![1,-F v / F w],fun e => one_ne_zero (congrFun e 0),by
      simp [plane,div_mul_cancel₀ _ j]⟩
  obtain ⟨s,j,e⟩ := b
  refine ⟨(‖s‖:ℂ)⁻¹ • s,?_,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr j)]
  rw [plane_scale,map_smul,e,smul_zero]

end ANNS.ChapterIII.Ohsawa.Hartogs
