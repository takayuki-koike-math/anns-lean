module

public import ANNS.ChapterIII.SerreNondegenerate

/-! # ANNS III.2.121. The canonical algebraic duality isomorphism, and finite Hausdorff quotient spaces -/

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
variable (h : P.Metric)
variable [CompactSpace X]
open Dolbeault ANNS.NonnegativeCohomology

def dolIso (hp : p + k = n) (hq : q + l = n) :
    Dol P p q ≃ₗ[ℂ] Module.Dual ℂ (Dol Q k l) :=
  LinearEquiv.ofBijective _ (B.perfect g hp hq).bijective_left

theorem dolIso_class (hp : p + k = n) (hq : q + l = n)
    (v : cycles (P.dbar ⊤ p) q) (w : cycles (Q.dbar ⊤ k) l) :
    B.dolIso g hp hq (classOf (P.dbar ⊤ p) (fun _ u ↦ P.dbar_square u) q v)
      (classOf (Q.dbar ⊤ k) (fun _ u ↦ Q.dbar_square u) l w) =
    B.integrate g w.val v.val := rfl

open FormTopology

omit [MeasurableSpace X] [BorelSpace X] in
include g in
theorem finite_quotient (C : Cover P) (p q : ℕ) :
    FiniteDimensional ℂ (C.topDol p q) ∧ T2Space (C.topDol p q) := by
  let H := P.metric_exists.some
  have := finite_harmonic g H p q
  have ht := Module.Finite.equiv ((harmonicIso g H p q).trans (C.algebraic p q).symm)
  exact ⟨ht,C.finite_hausdorff p q⟩

def topIso (C : Cover P) (D : Cover Q) (hp : p+k = n) (hq : q+l = n) :
    C.topDol p q ≃L[ℂ] StrongDual ℂ (D.topDol k l) := by
  obtain ⟨_,_⟩ := finite_quotient g C p q
  obtain ⟨_,_⟩ := finite_quotient g D k l
  exact (((C.algebraic p q).trans (B.dolIso g hp hq)).trans
    ((D.algebraic k l).dualMap.trans LinearMap.toContinuousLinearMap)).toContinuousLinearEquiv

theorem topIso_apply (C : Cover P) (D : Cover Q) (hp : p+k = n) (hq : q+l = n)
    (x : C.topDol p q) (y : D.topDol k l) :
    B.topIso g C D hp hq x y = B.pairingDol g p q k l (C.algebraic p q x)
      (D.algebraic k l y) := rfl

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
