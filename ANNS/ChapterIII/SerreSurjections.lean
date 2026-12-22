module

public import ANNS.ChapterIII.SerreFactorization

/-! # ANNS III.2.132. Surjectivity and the two injectivity tests under distributional comparison -/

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

theorem iota_surjective (hs : Surjective (B.supportedCurrent g C p q k l)) :
    Surjective (B.iota g C D L p q k l) := by
  rw [B.iota_factor]
  exact (C.evaluateGlobal_surjective p q).comp (hs.comp
    ((D.algebraicC k l L b).trans (toCurrentsC Q b k l)).surjective)

theorem iotaC_surjective (ho : Surjective (B.ordinaryCurrent g D L p q k l)) :
    Surjective (B.iotaC g C D L p q k l) := by
  rw [B.iotaC_factor]
  exact (D.evaluateLF_surjective k l L).comp
    (ho.comp ((C.algebraic p q).trans (toCurrents P b p q)).surjective)

theorem iota_iff_next (hs : Bijective (B.supportedCurrent g C p q k l)) :
    Bijective (B.iota g C D L p q k l) ↔ T2Space (C.topDol p (q+1)) := by
  rw [B.iota_factor]
  exact (Bijective.of_comp_iff _ (hs.comp
    ((D.algebraicC k l L b).trans (toCurrentsC Q b k l)).bijective)).trans
      (C.evaluateGlobal_bijective p q)

theorem iotaC_iff_transpose (ho : Bijective (B.ordinaryCurrent g D L p q k l)) :
    Bijective (B.iotaC g C D L p q k l) ↔ ExactTranspose (D.dCompact k L) l := by
  rw [B.iotaC_factor]
  exact (Bijective.of_comp_iff _
    (ho.comp ((C.algebraic p q).trans (toCurrents P b p q)).bijective)).trans
      (D.transpose_criterion k l L)

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
