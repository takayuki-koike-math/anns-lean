module

public import ANNS.ChapterIII.SerreSixConditions
public import ANNS.ChapterIII.ExcessDolbeault

/-! # ANNS III.2.132. Top antiholomorphic degree and the zero boundary convention -/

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

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
include b in
theorem above_top (p : ℕ) : Subsingleton (C.topDol p (n+1)) := by
  have : Subsingleton (Dol P p (n+1)) := Hodge.dol_excess b (Or.inr (by omega))
  exact (C.algebraic p (n+1)).injective.subsingleton

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
include b in
theorem last_evaluation (p : ℕ) : Bijective (C.evaluateGlobal p n) := by
  apply (C.evaluateGlobal_bijective p n).mpr
  have := above_top (b := b) C p
  infer_instance

theorem iota_top (hs : Bijective (B.supportedCurrent g C p n k 0)) :
    Bijective (B.iota g C D L p n k 0) ∧
    T2Space (C.topDol p (n+1)) ∧ T2Space (D.topDolC k 0 L) ∧
    ExactPrimal (D.dCompact k L) (D.sqCompact k L) 0 := by
  have := above_top (b := b) C p
  have ht := D.hausdorff_zeroC k L
  exact ⟨(B.iota_iff_next g C D L hs).mpr inferInstance,inferInstance,ht,
    (D.supported_criterion k 0 L).mpr ht⟩

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
