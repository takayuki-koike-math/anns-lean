module

public import ANNSUedaBridge.WeldingTranslation

/-! # ANNS III.3.11. Eliminating the smooth exterior mapping hypothesis. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

open scoped ComplexConjugate
variable {p q p₁ p₂ q₁ q₂ : ℝ}

variable {j : ℕ} {c : ℝ}

theorem exterior_uniformization : ExteriorUniformization := by
  intro f h i l
  have v : JordanDisk (moveBy (-f 0) f) :=
    ⟨⟨h.differentiableOn.add_const _,h.continuousOn.add continuousOn_const⟩,
      fun _ hx _ hy e => i hx hy (add_right_cancel e),l.move _⟩
  obtain ⟨g,w⟩ := smooth_exterior v (by simp [moveBy])
  have e : moveBy (f 0) (moveBy (-f 0) f) = f := by ext1; simp [moveBy]
  exact ⟨_,e ▸ w.move (f 0)⟩

end Welding

open Welding SmallCycles

/-- The smooth counterexample. Only the specified perturbation of a
quadratic linearizer is required. -/
theorem remark_3_11_of_perturbation (a : Perturbation) :
    ∃ (θ : ℝ) (g k : Circle ≃ₜ Circle), Irrational θ ∧
      HolomorphicTrace g ∧ HolomorphicTrace g.symm ∧
      SmoothTrace k ∧ SmoothTrace k.symm ∧
      (∀ z, g (k z) = k (Circle.exp (2*Real.pi*θ) * z)) ∧
      ∀ H : Circle → Circle, (∀ z, g (H z) = H (Circle.exp (2*Real.pi*θ) * z)) →
        ¬ HolomorphicTrace H :=
  remark_3_11 a exterior_uniformization
end
end ANNS.ChapterIII.Dynamics
