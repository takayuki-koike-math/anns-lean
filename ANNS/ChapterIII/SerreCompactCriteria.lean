module

public import ANNS.ChapterIII.SerreTwoDuals
public import ANNS.ChapterIII.SerreCompactTests
public import ANNS.ChapterIII.SerrePairedCriteria

/-! # ANNS III.2.132. Both annihilator identities on compact manifolds -/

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

omit [MeasurableSpace X] [BorelSpace X] in
include g in
theorem compact_annihilators (k l : ℕ) :
    ExactPrimal (D.dCompact k L) (D.sqCompact k L) l ∧
    ExactTranspose (D.dCompact k L) l := by
  let : ∀ j, FirstCountableTopology (D.LF k j L) := fun j ↦ D.lf_first k j L
  exact ⟨(D.supported_criterion k l L).mpr (finite_supported_quotient g D L k l).2,
    (transpose_iff_next (D.dCompact k L) (D.sqCompact k L) l).mpr
      (finite_supported_quotient g D L k (l+1)).2⟩

theorem iota_eq (hp : p+k = n) (hq : q+l = n) :
    ⇑(B.iota g C D L p q k l) = B.iotaCompact g C D L hp hq := rfl

theorem iotaC_eq (hp : p+k = n) (hq : q+l = n) :
    ⇑(B.iotaC g C D L p q k l) = B.iotaCCompact g C D L hp hq := rfl

theorem theorem_2_132_compact (hp : p+k = n) (hq : q+l = n) :
    (∃ e : D.topDolC k l L ≃L[ℂ] StrongDual ℂ (C.topDol p q),
      ⇑(B.iota g C D L p q k l) = e) ∧
    (∃ e : C.topDol p q ≃L[ℂ] StrongDual ℂ (D.topDolC k l L),
      ⇑(B.iotaC g C D L p q k l) = e) ∧
    T2Space (C.topDol p (q+1)) ∧ T2Space (D.topDolC k l L) ∧
    ExactPrimal (D.dCompact k L) (D.sqCompact k L) l ∧
    ExactTranspose (D.dCompact k L) l :=
  ⟨⟨_,B.iota_eq g C D L hp hq⟩,⟨_,B.iotaC_eq g C D L hp hq⟩,
    (finite_quotient g C p (q+1)).2,(finite_supported_quotient g D L k l).2,
    compact_annihilators g D L k l⟩

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
