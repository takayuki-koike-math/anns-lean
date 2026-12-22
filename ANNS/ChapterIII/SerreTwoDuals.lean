module

public import ANNS.ChapterIII.SerreSupportPerfect

/-! # ANNS III.2.132. The two canonical strong-dual isomorphisms on a compact manifold -/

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

open FormTopology
variable [CompactSpace X] (C : Cover P) (D : Cover Q) (L : CompactExhaustion X)

def iotaCompact (hp : p+k = n) (hq : q+l = n) :
    D.topDolC k l L ≃L[ℂ] StrongDual ℂ (C.topDol p q) := by
  obtain ⟨_,_⟩ := finite_quotient g C p q
  obtain ⟨_,_⟩ := finite_supported_quotient g D L k l
  let e := LinearEquiv.ofBijective _ (B.perfect_support g hp hq).bijective_right
  exact (((D.algebraicC k l L b).trans e).trans
    ((C.algebraic p q).dualMap.trans LinearMap.toContinuousLinearMap)).toContinuousLinearEquiv

def iotaCCompact (hp : p+k = n) (hq : q+l = n) :
    C.topDol p q ≃L[ℂ] StrongDual ℂ (D.topDolC k l L) := by
  obtain ⟨_,_⟩ := finite_quotient g C p q
  obtain ⟨_,_⟩ := finite_supported_quotient g D L k l
  let e := LinearEquiv.ofBijective _ (B.perfect_support g hp hq).bijective_left
  exact (((C.algebraic p q).trans e).trans
    ((D.algebraicC k l L b).dualMap.trans LinearMap.toContinuousLinearMap)).toContinuousLinearEquiv

theorem iotaCompact_apply (hp : p+k = n) (hq : q+l = n)
    (x : C.topDol p q) (y : D.topDolC k l L) :
    B.iotaCompact g C D L hp hq y x = B.pairingSupport g p q k l (C.algebraic p q x)
      (D.algebraicC k l L b y) := rfl

theorem iotaCCompact_apply (hp : p+k = n) (hq : q+l = n)
    (x : C.topDol p q) (y : D.topDolC k l L) :
    B.iotaCCompact g C D L hp hq x y = B.iotaCompact g C D L hp hq y x := rfl

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
