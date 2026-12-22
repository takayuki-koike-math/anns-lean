module

public import ANNS.ChapterIII.SerreCochainComparison

/-! # ANNS III.2.132. Comparison on cohomology with the smooth inclusion from III.2.116 -/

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

theorem ordinaryComparison_class (x : Dol P p q) :
    dualLFToCurrent B D L d hp hq (B.ordinaryComparison g D L p q k l x) =
      pairingFactor n p q k l • toCurrents P d p q x := by
  rw [inclusion_eq]
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let T := fromSmooth (D.dCompact k L) (D.sqCompact k L) l (P.dbar ⊤ p) q
    (B.asOrdinary g D L p k) (B.asOrdinary_signed g D L p k) v
  let w : cycles (P.currentDbar ⊤ p) q := ⟨P.embedForm ⊤ p q v.val,by
    change P.currentDbar ⊤ p q (P.embedForm ⊤ p q v.val) = 0
    rw [P.embedForm_dbar,show P.dbar ⊤ p q v.val = 0 from v.property,map_zero]⟩
  change dualLFToCurrent B D L d hp hq (Submodule.Quotient.mk T) =
    pairingFactor n p q k l • classOf (P.currentDbar ⊤ p) (fun _ y => P.currentDbar_square y) q w
  rw [← map_smul]
  exact dualLFToCurrent_mk B D L d hp hq T _ (asOrdinary_comparison B D L g hp hq v.val)

theorem compactComparison_class (x : Dolc P d p q) :
    dualGlobalToCurrent B D L d hp hq (B.flip.compactComparison g D k l p q x) =
      (2:ℂ)^n • toCurrentsC P d p q x := by
  rw [inclusionC_eq]
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let T := fromSmooth (D.differential k) (D.differential_sq k) l (dc P d p) q
    (B.flip.asSupported g D k p) (B.flip.asSupported_signed g D k p) v
  let w : cycles (dcK P d p) q :=
    ⟨⟨P.embedForm ⊤ p q v.val.val,embed_compact_value v.val⟩,by
      apply Subtype.ext
      change P.currentDbar ⊤ p q (P.embedForm ⊤ p q v.val.val) = 0
      have he : P.dbar ⊤ p q v.val.val = 0 :=
        congrArg Subtype.val (show dc P d p q v.val = 0 from v.property)
      rw [P.embedForm_dbar,he,map_zero]⟩
  change dualGlobalToCurrent B D L d hp hq (Submodule.Quotient.mk T) =
    (2:ℂ)^n • classOf (dcK P d p) (dcK_square P d p) q w
  rw [← map_smul]
  exact dualGlobalToCurrent_mk B D L d hp hq T _ (compact_action B D L g hp hq v.val)

end ANNS.ChapterIII.SupportDuality

