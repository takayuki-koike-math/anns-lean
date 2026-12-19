module

public import ANNS.ChapterIII.InverseNakano

/-! # ANNS III.2.108. The cost obtained from the inverse Nakano operator -/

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
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


open Finset
variable {u v : L2Forms g h p q} {f w : (x : X) → Fibre g h p q x}

/-- The integrand in the sharper estimate following (181). -/
def inverseWeight (hp : PositiveA g h p q) (u : L2Forms g h p q) (x : X) : ℝ :=
  (⟪inverseA g h hp x (sectionOf g h u x),sectionOf g h u x⟫_ℂ).re

theorem inverseWeight_congr (hp : PositiveA g h p q) (hf : Represents g h u f) :
    inverseWeight g h hp u =ᵐ[dV g] fun x ↦ (⟪inverseA g h hp x (f x),f x⟫_ℂ).re := by
  filter_upwards [(represents_eq_iff g h (sectionOf_rep g h u) hf).mp rfl] with x hx
  rw [inverseWeight,hx]

theorem inverse_cost (u : L2Forms g h p q) (hp : PositiveA g h p q)
    (hi : Integrable (inverseWeight g h hp u) (dV g)) :
    Cost g h u (inverseWeight g h hp u) := by
  refine ⟨fun x ↦ (Complex.nonneg_iff.mp
    ((positive_point g h hp x).inverse_positive (sectionOf g h u x))).1,hi,?_,?_⟩
  · intro a x
    rw [charge_eq]
    exact (positive_point g h hp x).nonneg.re_inner_nonneg_right _
  · intro a
    apply ae_of_all
    intro x
    rw [charge_eq]
    exact (positive_point g h hp x).cauchy (sectionOf g h u x) (atFibre g h p q x a)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
