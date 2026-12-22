module

public import ANNS.ChapterIII.SerreCurrentBridge

/-! # ANNS III.2.132. The two duality maps factor through the coordinate current comparison -/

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

theorem iota_factor (p q k l : ℕ) :
    ⇑(B.iota g C D L p q k l) =
      C.evaluateGlobal p q ∘ (B.supportedCurrent g C p q k l ∘
        ((D.algebraicC k l L b).trans (toCurrentsC Q b k l))) := by
  funext y
  simp only [Function.comp_apply,LinearEquiv.trans_apply,inclusionC_eq,
    supportedCurrent_incl]
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

theorem iotaC_factor (p q k l : ℕ) :
    ⇑(B.iotaC g C D L p q k l) =
      D.evaluateLF k l L ∘ (B.ordinaryCurrent g D L p q k l ∘
        ((C.algebraic p q).trans (toCurrents P b p q))) := by
  funext x
  simp only [Function.comp_apply,LinearEquiv.trans_apply,inclusion_eq,ordinaryCurrent_incl]
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rfl

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
