module

public import ANNS.ChapterIII.SerrePairedCriteria
public import ANNS.ChapterIII.SerreTopologicalCriterion
public import Mathlib.Tactic.TFAE

/-! # ANNS III.2.132. Six equivalent conditions, isolating the noncompact analytic inputs -/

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

/-- Read the complementary degrees as `(p,q)`, `(k,l+1)`.
The comparison hypotheses are about specific maps on current cohomology.
The final three hypotheses isolate the topological upgrade on pp. 480–481. -/
theorem theorem_2_132_of_comparison
    (hs : Bijective (B.supportedCurrent g C p q k (l+1)))
    (ho : Surjective (B.ordinaryCurrent g D L p q k (l+1)))
    (hs' : Surjective (B.supportedCurrent g C p (q+1) k l))
    (ho' : Bijective (B.ordinaryCurrent g D L p (q+1) k l))
    (hc : Continuous (B.iota g C D L p q k (l+1)))
    (hopen : Bijective (B.iota g C D L p q k (l+1)) → IsOpenMap (B.iota g C D L p q k (l+1)))
    (hopen' : Bijective (B.iotaC g C D L p (q+1) k l) → IsOpenMap (B.iotaC g C D L p (q+1) k l)) :
    List.TFAE [
      IsTVSIso (B.iota g C D L p q k (l+1)),
      IsTVSIso (B.iotaC g C D L p (q+1) k l),
      T2Space (C.topDol p (q+1)),
      T2Space (D.topDolC k (l+1) L),
      ExactTranspose (D.dCompact k L) l,
      ExactPrimal (D.dCompact k L) (D.sqCompact k L) (l+1)] := by
  tfae_have 1 ↔ 3 := (tvs_iff _ hc hopen).trans (B.iota_iff_next g C D L hs)
  tfae_have 2 ↔ 5 := (tvs_iff _ (B.continuous_iotaC g C D L _ _ _ _) hopen').trans
    (B.iotaC_iff_transpose g C D L ho')
  tfae_have 5 ↔ 3 := B.test_transpose_iff g C D L hs' ho'
  tfae_have 3 ↔ 4 := B.hausdorff_shift g C D L hs ho
  tfae_have 6 ↔ 4 := D.supported_criterion _ _ L
  tfae_finish

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
