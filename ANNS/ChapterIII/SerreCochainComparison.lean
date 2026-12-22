module

public import ANNS.ChapterIII.SerreInsertedIntegral

/-! # ANNS III.2.132. The smooth integral pairings as cochains, with normalization -/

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

open MeasureTheory OneOne Bidegree.FiberHodge HodgeVolume Dolbeault
open Bidegree.WithFrame.Connection
variable {d : A.Pure n} (g : Fundamental.Metric d)
open DolbeaultQuotient ANNS.NonnegativeCohomology
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable (hp : p+k = n) (hq : q+l = n)

theorem asOrdinary_comparison (v : P.Form ⊤ p q) :
    toBundleCurrent B D L d hp hq (B.asOrdinary g D L p k l q v) =
      pairingFactor n p q k l • P.embedForm ⊤ p q v := by
  apply (toBundleCurrent_eq_iff B D L d hp hq _ _).mpr
  intro c i η t
  change B.integrate g (readLF D L k l (partnerInsert B D L c k l i η)) v =
    action c.domain (pairingFactor n p q k l • (P.embedForm ⊤ p q v).val ⟨c,le_top⟩ i) η
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact integrate_insert B D L c g v i t

theorem asSupported_comparison (v : compactA P d p q) :
    fromGlobalDual B D L d hp hq (B.flip.asSupported g D k p l q v) =
      (2:ℂ)^n • P.embedForm ⊤ p q v.val := by
  apply (toBundleCurrent_eq_iff B D L d hp hq
    (testRestriction D L k l (B.flip.asSupported g D k p l q v)) _).mpr
  intro c i η t
  change B.flip.integrate g v.val (readLF D L k l (partnerInsert B D L c k l i η)) =
    action c.domain ((2:ℂ)^n • (P.embedForm ⊤ p q v.val).val ⟨c,le_top⟩ i) η
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact integrate_flip_insert B D L c g v.val i t

omit [MeasurableSpace X] [BorelSpace X] in
theorem embed_compact_value (v : compactA P d p q) :
    P.embedForm ⊤ p q v.val ∈ compactK P d p q :=
  (Dolbeault.embed_compact d v.val).mpr v.property

theorem compact_action (v : compactA P d p q) :
    toCompactCurrent B D L d hp hq (B.flip.asSupported g D k p l q v) =
      (2:ℂ)^n • (⟨P.embedForm ⊤ p q v.val,embed_compact_value v⟩ : compactK P d p q) :=
  Subtype.ext (asSupported_comparison B D L g hp hq v)

end ANNS.ChapterIII.SupportDuality
