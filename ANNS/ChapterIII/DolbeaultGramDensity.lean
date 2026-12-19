module

public import ANNS.ChapterIII.DolbeaultProbeDuality
public import ANNS.ChapterIII.EnergyOnTuples
public import ANNS.ChapterIII.PairedLebesgue

/-! # ANNS III.2.120. The actual Gram density of every bidegree in paired coordinates -/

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

def letter (i : Rows a p q) := unit (relabel a.val.dim r p q i)

def weight (y : Paired.Model a.val.dim) : ℂ :=
  factor g a.val.e (Paired.join a.val.dim y)

def gram (p q : ℕ) (y : Paired.Model a.val.dim) :
    Matrix (Rows a p q) (Rows a p q) ℂ :=
  Matrix.of fun i j ↦ weight g a y *
    entry g h a (Paired.join a.val.dim y) (letter a i) (letter a j)

def field (v : Rows a p q → ℂ) := ∑ i, v i • letter a i

omit [T2Space X]

theorem field_coord (v : Rows a p q → ℂ) (i : Rows a p q) :
    coord (relabel a.val.dim r p q i) (field a v) = v i := by
  simp [field,letter,map_sum,coord_unit]

theorem field_read (v : D.Global p q) (hy : y ∈ Domain a) :
    field a (fun i ↦ detect D a i y v) = value (Paired.join a.val.dim y) (columnAt D a v) := by
  refine Eq.trans ?_ (expand_column D a v hy)
  exact Fintype.sum_equiv (relabel a.val.dim r p q) _ _ fun _ ↦ rfl

theorem gram_field (y : Paired.Model a.val.dim) (v : Rows a p q → ℂ) (i : Rows a p q) :
    (gram g h a p q y *ᵥ conj v) i =
      weight g a y * entry g h a (Paired.join a.val.dim y) (letter a i) (field a v) := by
  simp only [mulVec,dotProduct,gram,Matrix.of_apply,field,map_sum,map_smulₛₗ,smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    change _ * conj (v j) = _
    ring

theorem gram_smooth (p q : ℕ) (hy : y ∈ Domain a) : SmoothAt (gram g h a p q) y := by
  have hz : Paired.join _ y ∈ a.val.domain := hy
  have hw := Complex.ofRealCLM.contDiff.contDiffAt.comp y
    (((factor_smooth g a.val.admitted).contDiffAt (a.val.e.open_target.mem_nhds hz.1)).comp y
      (Paired.join _).contDiff.contDiffAt)
  intro i j
  exact hw.mul (((entry_smooth g h a (letter a i) (letter a j)).contDiffAt
    (a.val.domain.isOpen.mem_nhds hz)).comp y (Paired.join _).contDiff.contDiffAt)

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
