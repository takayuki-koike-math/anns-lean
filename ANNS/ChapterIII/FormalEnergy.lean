module

public import ANNS.ChapterIII.FormalLaplacians

/-! # ANNS III.2.106. Integration by parts for the two smooth Laplacians -/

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

open NormalCoordinates

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

def l2Norm (g : Fundamental.Metric b) (h : P.Metric) (u : P.MixedForm ⊤) :=
  Real.sqrt (l2 g h u u).re

theorem l2_nonneg (u : P.MixedForm ⊤) : 0 ≤ (l2 g h u u).re := by
  by_cases hi : Integrable (point g h u u) (dV g)
  · have hr : (∫ y,(point g h u u y).re ∂dV g) = (l2 g h u u).re := integral_re hi
    rw [← hr]
    exact integral_nonneg fun y ↦ (Complex.nonneg_iff.mp (point_ge g h u y)).1
  · rw [l2,integral_undef hi,Complex.zero_re]

theorem l2_self (u : P.MixedForm ⊤) :
    l2 g h u u = ((l2Norm g h u ^ 2 : ℝ) : ℂ) := by
  rw [l2Norm,Real.sq_sqrt (l2_nonneg _ _ _)]
  apply Complex.ext
  · rfl
  · have he := congrArg Complex.im (l2_symm g h u u)
    rw [Complex.conj_im] at he
    rw [Complex.ofReal_im]
    linarith

variable [T2Space X]

theorem formal_energy {u : P.MixedForm ⊤} (hu : Compact u)
    {D B : Module.End ℂ (P.MixedForm ⊤)} (he : Formal g h D B) :
    l2 g h ((D * B + B * D) u) u =
      ((l2Norm g h (D u) ^ 2 + l2Norm g h (B u) ^ 2 : ℝ) : ℂ) := by
  change l2 g h (D (B u) + B (D u)) u = _
  rw [l2_add _ _ _ _ hu,he (D u) u (Or.inr hu),l2_symm g h (D (B u)) u,
    ← he u (B u) (Or.inl hu),l2_self g h (B u),l2_self g h (D u),Complex.conj_ofReal,
    Complex.ofReal_add,add_comm]

theorem box_energy {u : P.MixedForm ⊤} (hu : Compact u) :
    l2 g h (box g h ⊤ u) u =
      ((l2Norm g h (anti P ⊤ u) ^ 2 + l2Norm g h (antiDag g h ⊤ u) ^ 2 : ℝ) : ℂ) :=
  formal_energy g h hu (anti_formal g h)

theorem boxPrime_energy {u : P.MixedForm ⊤} (hu : Compact u) :
    l2 g h (boxPrime g h ⊤ u) u =
      ((l2Norm g h (hol h ⊤ u) ^ 2 + l2Norm g h (holDag g P ⊤ u) ^ 2 : ℝ) : ℂ) :=
  formal_energy g h hu (hol_formal g h)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
