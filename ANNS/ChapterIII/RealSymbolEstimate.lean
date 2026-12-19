module

public import ANNS.ChapterIII.DualSymbolTransport

/-! # ANNS III.2.107. The dimension-free exterior symbol estimate in every frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

open Complex
variable {φ : H n → ℝ} {z : H n}

theorem principal_real (t : Side) (hφ : DifferentiableAt ℝ φ z) (u : Coeff n r)
    (i : Fin r) :
    principal t (ofReal ∘ φ) z u i =
      symbolPlus t (dualSide t 1 φ z) (u i) := by
  rw [principal,Fintype.sum_sum_type,Pi.add_apply,symbolPlus_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,← Finset.sum_add_distrib,dualSide_id t hφ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change fderiv ℝ (ofReal ∘ φ) z (OneOne.e j) • (((1/2:ℂ) • basisGen t j) * u i) +
    fderiv ℝ (ofReal ∘ φ) z (Complex.I • OneOne.e j) •
      ((((1/2:ℂ) * phaseD t) • basisGen t j) * u i) = _
  simp only [smul_mul_assoc,smul_smul,← add_smul]
  congr 1
  ring

theorem real_symbol_estimate (t : Side) (hφ : DifferentiableAt ℝ φ z)
    {G : Mat n} (hG : G.PosDef) {M : Mat r} (hM : M.PosDef) {ε : ℝ}
    (hb : ∀ v, |fderiv ℝ φ z v| ^ 2 ≤ ε^2 * OneOne.g G v v) (u : Coeff n r) :
    let v := principal t (ofReal ∘ φ) z u
    (fiber G M v v).re ≤ ε^2 / 2 * (fiber G M u u).re := by
  obtain ⟨B,_,e⟩ := formula_97 hG
  intro v
  have hv : back B ∘ v = symbolPlus t (dualSide t B φ z) ∘ (back B ∘ u) := by
    funext i
    simp only [Function.comp_apply,v,principal_real t hφ,back_symbol]
  rw [fiber_normal e,fiber_normal e,hv]
  exact (symbol_energy_le _ _ hM _).trans (mul_le_mul_of_nonneg_right (dualSide_le t e hφ hb)
    (Complex.nonneg_iff.mp (fiber_nonneg Matrix.PosDef.one hM _)).1)

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
