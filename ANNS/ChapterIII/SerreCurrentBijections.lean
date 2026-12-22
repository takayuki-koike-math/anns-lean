module

public import ANNS.ChapterIII.SerreSmoothClasses

/-! # ANNS III.2.132. The two current comparisons are bijections in every complementary degree -/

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

theorem ordinaryCurrent_formula (x : DolK P p q) :
    dualLFToCurrent B D L d hp hq (B.ordinaryCurrent g D L p q k l x) =
      pairingFactor n p q k l • x := by
  change dualLFToCurrent B D L d hp hq
    (B.ordinaryComparison g D L p q k l ((toCurrents P d p q).symm x)) = _
  rw [ordinaryComparison_class B D L g hp hq,LinearEquiv.apply_symm_apply]

theorem supportedCurrent_formula (x : DolKc P d p q) :
    dualGlobalToCurrent B D L d hp hq (B.flip.supportedCurrent g D k l p q x) =
      (2:ℂ)^n • x := by
  change dualGlobalToCurrent B D L d hp hq
    (B.flip.compactComparison g D k l p q ((toCurrentsC P d p q).symm x)) = _
  rw [compactComparison_class B D L g hp hq,LinearEquiv.apply_symm_apply]

theorem bijective_of_scaled {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] (u : E →ₗ[ℂ] F) (e : F ≃ₗ[ℂ] E)
    {c : ℂ} (hc : c ≠ 0) (h : ∀ v, e (u v) = c • v) : Bijective u := by
  constructor
  · intro v w hw
    have he := congrArg e hw
    rw [h,h] at he
    exact (smul_right_injective E hc) he
  intro y
  exact ⟨c⁻¹ • e y,e.injective (by rw [h,smul_inv_smul₀ hc])⟩

include hp hq in
theorem ordinaryCurrent_bijective :
    Bijective (B.ordinaryCurrent g D L p q k l) :=
  bijective_of_scaled _ (dualLFToCurrent B D L d hp hq) (pairingFactor_ne n p q k l)
    (ordinaryCurrent_formula B D L g hp hq)

include L hp hq in
theorem supportedCurrent_bijective (C : Cover P) :
    Bijective (B.supportedCurrent g C p q k l) := by
  have h : k+p = n := (Nat.add_comm _ _).trans hp
  have t : l+q = n := (Nat.add_comm _ _).trans hq
  exact bijective_of_scaled _ (dualGlobalToCurrent B.flip C L d h t)
    (pow_ne_zero n (by norm_num : (2:ℂ) ≠ 0)) (supportedCurrent_formula B.flip C L g h t)

end ANNS.ChapterIII.SupportDuality
