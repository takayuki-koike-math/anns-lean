module

public import ANNS.ChapterIII.DolbeaultGramDensity

/-! # ANNS III.2.120. Gram densities of global smooth forms -/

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

def components (v : D.Global p q) (y : Paired.Model a.val.dim) : Rows a p q → ℂ :=
  fun i ↦ detect D a i y v

def coefficient (v : D.Global p q) (i : Rows a p q) (y : Paired.Model a.val.dim) : ℂ :=
  (gram g h a p q y *ᵥ conj (components D a v y)) i

theorem components_smooth (v : D.Global p q) (i : Rows a p q) :
    ContDiffOn ℝ ∞ (fun y ↦ components D a v y i) (Domain a) :=
  entryR_smooth i (columnAt D a v)

theorem coefficient_smooth (v : D.Global p q) (i : Rows a p q) :
    ContDiffOn ℝ ∞ (coefficient g h D a v i) (Domain a) := by
  intro y hy
  change ContDiffWithinAt ℝ ∞ (fun z ↦ ∑ j, gram g h a p q z i j *
    conj (components D a v z j)) _ _
  apply ContDiffWithinAt.sum
  intro j _
  exact ((gram_smooth g h a p q hy i j).contDiffWithinAt).mul
    ((Complex.conjCLE.contDiff.comp_contDiffOn (components_smooth D a v j)) y hy)

theorem coefficient_value (v : D.Global p q) (hy : y ∈ Domain a) (i : Rows a p q) :
    coefficient g h D a v i y = weight g a y * entry g h a (Paired.join a.val.dim y)
      (letter a i) (value (Paired.join a.val.dim y) (columnAt D a v)) := by
  rw [coefficient,gram_field]
  unfold components
  rw [field_read D a v hy]

theorem integrated_columns (u v : D.Global p q) (hy : y ∈ Domain a) :
    ∑ i, coefficient g h D a v i y * components D a u y i =
      weight g a y * point g h (mixed D p q u) (mixed D p q v)
        (a.val.e.symm (Paired.join a.val.dim y)) := by
  let z : a.val.domain := ⟨_,hy⟩
  rw [entry_point g h _ _ a z]
  change _ = weight g a y * entry g h a (Paired.join a.val.dim y)
      (value _ (columnAt D a u)) (value _ (columnAt D a v))
  rw [← field_read D a u hy]
  simp only [field,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum,coefficient_value g h D a v hy,components]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
