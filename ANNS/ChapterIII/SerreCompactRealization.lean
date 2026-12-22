module

public import ANNS.ChapterIII.SerreCompactCriteria

/-! # ANNS III.2.132. On compact manifolds the comparison with distributions is an isomorphism -/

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

open Hodge Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open MeasureTheory HodgeVolume
variable {b : A.Pure n} (g : Fundamental.Metric b)
variable {k l : ℕ} {K : Set X}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open Dolbeault ANNS.NonnegativeCohomology

open FormTopology DolbeaultQuotient
variable (C : Cover P) (D : Cover Q) (L : CompactExhaustion X)

variable [CompactSpace X]

include D L in
theorem supportedCurrent_bijective (hp : p+k = n) (hq : q+l = n) :
    Bijective (B.supportedCurrent g C p q k l) := by
  have hi : Bijective (B.iota g C D L p q k l) := (B.iotaCompact g C D L hp hq).bijective
  have he := (C.evaluateGlobal_bijective p q).mpr (finite_quotient g C p (q+1)).2
  rw [B.iota_factor,Bijective.of_comp_iff' he,Bijective.of_comp_iff _
    ((D.algebraicC k l L b).trans (toCurrentsC Q b k l)).bijective] at hi
  exact hi

include C in
theorem ordinaryCurrent_bijective (hp : p+k = n) (hq : q+l = n) :
    Bijective (B.ordinaryCurrent g D L p q k l) := by
  have hi : Bijective (B.iotaC g C D L p q k l) := (B.iotaCCompact g C D L hp hq).bijective
  have he := (D.transpose_criterion k l L).mpr (compact_annihilators g D L k l).2
  rw [B.iotaC_factor,Bijective.of_comp_iff' he,Bijective.of_comp_iff _
    ((C.algebraic p q).trans (toCurrents P b p q)).bijective] at hi
  exact hi

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
