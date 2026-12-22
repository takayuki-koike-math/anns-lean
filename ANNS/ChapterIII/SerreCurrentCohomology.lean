module

public import ANNS.ChapterIII.SerreCurrentExcess
public import ANNS.ChapterIII.SerreCurrentBridge

/-! # ANNS III.2.132. The two comparisons of continuous dual cohomology with current cohomology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
variable {P : Presentation A V r}
variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)] {Q : Presentation A W r}
open Hodge Hodge.DisplayProbe Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction
open Bidegree.Frame
variable [T2Space X] (B : Partners P Q) (D : Cover Q) (L : CompactExhaustion X)
    {p q k l n : ℕ} (a b : P.Display)
open Dolbeault DolbeaultQuotient ANNS.NonnegativeCohomology
variable [SigmaCompactSpace X] (d : A.Pure n) (hp : p+k = n) (hq : q+l = n)

def lfReversal : Reversal (D.dCompact k L) (P.currentDbar ⊤ p) n where
  equiv i j e := lfCurrentEquiv B D L d hp e
  differential i j e :=
    ⟨(-1:ℂ)^(p+i+1),pow_ne_zero _ (by norm_num),toBundleCurrent_dbar B D L d hp e⟩
  above_test := above_lf D L d k
  above_current := above_current d p

def globalReversal : Reversal (D.differential k) (dcK P d p) n where
  equiv i j e := globalCurrentEquiv B D L d hp e
  differential i j e :=
    ⟨(-1:ℂ)^(p+i+1),pow_ne_zero _ (by norm_num),toCompactCurrent_dbar B D L d hp e⟩
  above_test := above_global D d k
  above_current := above_compact_current d p

def dualLFToCurrent : D.dualLF k l L ≃ₗ[ℂ] DolK P p q :=
  (lfReversal B D L d hp).onCohomology (D.sqCompact k L)
    (fun _ v => P.currentDbar_square v) hq

def dualGlobalToCurrent : D.dualGlobal k l ≃ₗ[ℂ] DolKc P d p q :=
  (globalReversal B D L d hp).onCohomology (D.differential_sq k)
    (dcK_square P d p) hq

theorem dualLFToCurrent_mk (T : closedDual (D.dCompact k L) (D.sqCompact k L) l)
    (w : cycles (P.currentDbar ⊤ p) q)
    (e : toBundleCurrent B D L d hp hq T.val = w.val) :
    dualLFToCurrent B D L d hp hq (Submodule.Quotient.mk T) =
      classOf (P.currentDbar ⊤ p) (fun _ v => P.currentDbar_square v) q w :=
  congrArg (classOf (P.currentDbar ⊤ p) (fun _ v => P.currentDbar_square v) q)
    (show (lfReversal B D L d hp).onCycles (D.sqCompact k L) hq T = w from Subtype.ext e)

theorem dualGlobalToCurrent_mk (T : closedDual (D.differential k) (D.differential_sq k) l)
    (w : cycles (dcK P d p) q) (e : toCompactCurrent B D L d hp hq T.val = w.val) :
    dualGlobalToCurrent B D L d hp hq (Submodule.Quotient.mk T) =
      classOf (dcK P d p) (dcK_square P d p) q w :=
  congrArg (classOf (dcK P d p) (dcK_square P d p) q)
    (show (globalReversal B D L d hp).onCycles (D.differential_sq k) hq T = w from Subtype.ext e)

end ANNS.ChapterIII.SupportDuality
