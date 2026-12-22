module

public import ANNS.ChapterIII.SerrePartnerDisplay
public import ANNS.ChapterIII.BundleMetric
public import ANNS.ChapterIII.StarBidegree
public import ANNS.ChapterIII.FormAssembly

/-! # ANNS III.2.121. Transforming a Hermitian pairing in each variable -/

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

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace Partners
variable (B : Partners P Q)

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
variable (h : P.Metric) (a d : P.Display)

theorem basis_change (ha : x ∈ a.base) (i : Fin r) :
    ∑ j, a.coefficient d j i x • a.basisVector x j = d.basisVector x i :=
  (a.basis_expand x (a.frame.read x (d.basisVector x i))).symm.trans
    (a.frame.write_read (a.valid ha) _)

theorem metric_left (ha : x ∈ a.base) (i : Fin r) (u : V x) :
    ∑ j, a.coefficient d j i x * h.form x (a.basisVector x j) u =
      h.form x (d.basisVector x i) u := by
  rw [← basis_change a d ha i,map_sum,LinearMap.sum_apply]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]

theorem metric_right (ha : x ∈ a.base) (i : Fin r) (u : V x) :
    ∑ j, h.form x u (a.basisVector x j) * conj (a.coefficient d j i x) =
      h.form x u (d.basisVector x i) := by
  rw [← basis_change a d ha i,map_sum]
  simp only [map_smulₛₗ,smul_eq_mul,mul_comm (conj _)]

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
