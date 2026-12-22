module

public import ANNS.ChapterIII.SerreSmoothCurrents

/-! # ANNS III.2.132. From distribution columns to the transposed test complexes via III.2.116 -/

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

def compactComparison (p q k l : ℕ) : Dolc Q b k l →ₗ[ℂ] C.dualGlobal p q :=
  smoothComparison (C.differential p) (C.differential_sq p) q (dc Q b k) (dc_square Q b k) l
    (B.asSupported g C p k) (B.asSupported_signed g C p k)

def ordinaryComparison (p q k l : ℕ) : Dol P p q →ₗ[ℂ] D.dualLF k l L :=
  smoothComparison (D.dCompact k L) (D.sqCompact k L) l
    (P.dbar ⊤ p) (fun _ v ↦ P.dbar_square v) q
    (B.asOrdinary g D L p k) (B.asOrdinary_signed g D L p k)

def supportedCurrent (p q k l : ℕ) : DolKc Q b k l →ₗ[ℂ] C.dualGlobal p q :=
  (B.compactComparison g C p q k l).comp (toCurrentsC Q b k l).symm.toLinearMap

def ordinaryCurrent (p q k l : ℕ) : DolK P p q →ₗ[ℂ] D.dualLF k l L :=
  (B.ordinaryComparison g D L p q k l).comp (toCurrents P b p q).symm.toLinearMap

theorem supportedCurrent_incl (p q : ℕ) (w : Dolc Q b k l) :
    B.supportedCurrent g C p q k l (inclusionC Q b k l w) =
    B.compactComparison g C p q k l w := by
  rw [← inclusionC_eq,supportedCurrent,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

theorem ordinaryCurrent_incl (k l : ℕ) (v : Dol P p q) :
    B.ordinaryCurrent g D L p q k l (inclusion P p q v) =
    B.ordinaryComparison g D L p q k l v := by
  rw [← inclusion_eq P b,ordinaryCurrent,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
