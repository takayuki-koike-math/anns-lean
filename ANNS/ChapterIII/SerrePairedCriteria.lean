module

public import ANNS.ChapterIII.SerreSurjections

/-! # ANNS III.2.132. The two unreduced cohomologies and the two annihilator criteria -/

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

theorem iota_iff_supported
    (hs : Surjective (B.iota g C D L p q k l))
    (ho : Surjective (B.iotaC g C D L p q k l)) :
    Bijective (B.iota g C D L p q k l) ↔ T2Space (D.topDolC k l L) := by
  let : PolynormableSpace ℂ (D.topDolC k l L) :=
    group_polynormable (D.dCompact k L) (D.sqCompact k L) l
  exact paired_iff _ _ (fun _ _ ↦ rfl) hs ho

theorem iotaC_iff_ordinary
    (hs : Surjective (B.iota g C D L p q k l))
    (ho : Surjective (B.iotaC g C D L p q k l)) :
    Bijective (B.iotaC g C D L p q k l) ↔ T2Space (C.topDol p q) := by
  let : PolynormableSpace ℂ (C.topDol p q) :=
    group_polynormable (C.differential p) (C.differential_sq p) q
  exact paired_iff _ _ (fun _ _ ↦ rfl) ho hs

theorem hausdorff_shift (hs : Bijective (B.supportedCurrent g C p q k l))
    (ho : Surjective (B.ordinaryCurrent g D L p q k l)) :
    T2Space (C.topDol p (q+1)) ↔ T2Space (D.topDolC k l L) :=
  (B.iota_iff_next g C D L hs).symm.trans (B.iota_iff_supported g C D L
    (B.iota_surjective g C D L hs.2) (B.iotaC_surjective g C D L ho))

theorem test_transpose_iff (hs : Surjective (B.supportedCurrent g C p q k l))
    (ho : Bijective (B.ordinaryCurrent g D L p q k l)) :
    ExactTranspose (D.dCompact k L) l ↔ T2Space (C.topDol p q) :=
  (B.iotaC_iff_transpose g C D L ho).symm.trans (B.iotaC_iff_ordinary g C D L
    (B.iota_surjective g C D L hs) (B.iotaC_surjective g C D L ho.2))

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
