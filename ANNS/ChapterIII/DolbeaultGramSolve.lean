module

public import ANNS.ChapterIII.DolbeaultGramInverse

/-! # ANNS III.2.120. Recovery of a smooth vector from smooth density coefficients -/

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


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

open FormTopology Dolbeault
variable [CompactSpace X] (D : Cover P) (p q : ℕ)

namespace DisplayProbe.LaplaceChart
open LocalDolbeault TensorProduct ANNS.EllipticLocal
variable {p q} (a : P.Inside ⊤) (l : Slot a.val.dim r p q) (φ : Bidegree.Test a.val.domain)
omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

omit [CompactSpace X]
open AnalyticGeometry.Integration.Restriction
open scoped ComplexConjugate
variable {y : Paired.Model a.val.dim}

omit [T2Space X]

abbrev Data (a : P.Inside ⊤) (p q : ℕ) := Rows a p q → Paired.Model a.val.dim → ℂ

def solve (f : Data a p q) (i : Rows a p q) (y : Paired.Model a.val.dim) : ℂ :=
  conj (((gram g h a p q y)⁻¹ *ᵥ fun j ↦ f j y) i)

theorem solve_smooth (f : Data a p q) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Domain a))
    (i : Rows a p q) : ContDiffOn ℝ ∞ (solve g h a f i) (Domain a) := by
  apply Complex.conjCLE.contDiff.comp_contDiffOn
  change ContDiffOn ℝ ∞ (fun y ↦ ∑ j, (gram g h a p q y)⁻¹ i j * f j y) _
  exact ContDiffOn.sum fun j _ ↦
    (show ContDiffOn ℝ ∞ (fun y ↦ (gram g h a p q y)⁻¹ i j) _
      from fun _ hy ↦ (inverse_smooth g h a _ _ hy i j).contDiffWithinAt).mul (hf j)

theorem solve_eq (f : Data a p q) (hy : y ∈ Domain a) :
    gram g h a p q y *ᵥ conj (fun i ↦ solve g h a f i y) = (fun j ↦ f j y) := by
  rw [show conj (fun i ↦ solve g h a f i y) =
        ((gram g h a p q y)⁻¹ *ᵥ fun j ↦ f j y)
        from funext fun i ↦ starRingEnd_self_apply _,
      mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (gram_unit g h a _ _ hy)),
      one_mulVec]

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
