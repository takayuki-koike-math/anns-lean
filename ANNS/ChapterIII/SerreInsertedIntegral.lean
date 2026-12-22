module

public import ANNS.ChapterIII.SerreInsertedWedge

/-! # ANNS III.2.132. Exact factor and sign between the global pairings and the coordinate actions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2650000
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
variable (v : P.Form ⊤ p q) (i : Fin r) {η : Tests a.domain}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

theorem integrate_flip_insert (t : η ∈ forms (Test a.domain) a.dim k l) :
    B.flip.integrate g v (readLF D L k l (partnerInsert B D L a k l i η)) =
      (2:ℂ)^n * action a.domain ((P.embedForm ⊤ p q v).val ⟨a,le_top⟩ i) η := by
  rw [Partners.integrate,Hodge.integral_chart g _ (partnerChart B a)
    (inserted_wedge_outside B D L a g v i η k l),inserted_wedge B D L a v i t]
  have he : (2:ℂ)^a.dim * action a.domain ((P.embedForm ⊤ p q v).val ⟨a,le_top⟩ i) η =
      (2:ℂ)^n * action a.domain ((P.embedForm ⊤ p q v).val ⟨a,le_top⟩ i) η := by
    by_cases h : (a.base : Set X).Nonempty
    · exact congrArg (fun m : ℕ => (2:ℂ)^m * action a.domain
        ((P.embedForm ⊤ p q v).val ⟨a,le_top⟩ i) η) (current_dim a d h)
    have hη : η = 0 := a.test_ext fun x hx => (h ⟨x,hx⟩).elim
    rw [hη,map_zero,mul_zero,mul_zero]
  refine Eq.trans ?_ he
  exact congrArg ((2:ℂ)^a.dim * ·) (smooth_action_integral (v.val ⟨a,le_top⟩ i) η).2.symm

def pairingFactor (n p q k l : ℕ) : ℂ := ((-1:ℂ)^((k+l)*(p+q)))⁻¹ * 2^n

theorem pairingFactor_ne (n p q k l : ℕ) : pairingFactor n p q k l ≠ 0 :=
  mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ (by norm_num))

theorem integrate_insert (t : η ∈ forms (Test a.domain) a.dim k l) :
    B.integrate g (readLF D L k l (partnerInsert B D L a k l i η)) v =
      pairingFactor n p q k l * action a.domain ((P.embedForm ⊤ p q v).val ⟨a,le_top⟩ i) η := by
  have he := integrate_flip_insert B D L a g v i t
  rw [B.integrate_flip] at he
  rw [pairingFactor,mul_assoc,← he,inv_mul_cancel_left₀ (pow_ne_zero _ (by norm_num))]

end ANNS.ChapterIII.SupportDuality
