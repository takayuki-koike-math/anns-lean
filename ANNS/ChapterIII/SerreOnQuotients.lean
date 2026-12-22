module

public import ANNS.ChapterIII.SerreSeparateIntegral
public import ANNS.ChapterIII.SerreTestComplexes

/-! # ANNS III.2.132. A separately continuous pairing on the two actual quotient spaces -/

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

def onTop (p q k l : ℕ) :
    C.topDol p q →ₗ[ℂ] Module.Dual ℂ (D.topDolC k l L) :=
  ((((B.pairingSupport g p q k l).comp (C.algebraic p q).toLinearMap).flip).comp
    (D.algebraicC k l L b).toLinearMap).flip

theorem onTop_right (y : D.topDolC k l L) (p q : ℕ) :
    Continuous (fun x : C.topDol p q ↦ B.onTop g C D L p q k l x y) := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  apply (quotient_map (C.differential p) (C.differential_sq p) q).continuous_iff.mpr
  exact (B.integral_continuous g C p q (D.compactForm k l L b w.val)).comp
    (cycles (delta (C.differential p)) q).subtypeL.continuous

theorem onTop_left (x : C.topDol p q) (k l : ℕ) :
    Continuous (fun y : D.topDolC k l L ↦ B.onTop g C D L p q k l x y) := by
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  apply (quotient_map (D.dCompact k L) (D.sqCompact k L) l).continuous_iff.mpr
  exact (B.integralLF_continuous g D L k l (C.readForm p q v.val)).comp
    (cycles (delta (D.dCompact k L)) l).subtypeL.continuous

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
