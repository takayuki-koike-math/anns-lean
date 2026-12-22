module

public import ANNS.ChapterIII.CurrentCarriedTest
public import ANNS.ChapterIII.SmoothCurrentCoordinateChange

/-! # ANNS III.2.146. Action of a smooth current in the normalization of (201) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
    {P : Presentation A V r} (a : P.Display)

open Hodge
open AnalyticGeometry.Integration.Restriction
open scoped Manifold
variable {K J : Set X} {α : P.BaseForm ⊤}

theorem smooth_integral (v : Local Ω) (η : Field (Test Ω) n) :
    IntegrableOn (fun z => density n (evaluate Ω z (v * includeForm Ω η))) (Ω : Set (H n)) ∧
    action Ω (asCurrent Ω v) η =
      ∫ z in (Ω : Set (H n)), density n (evaluate Ω z (v * includeForm Ω η)) := by
  induction v using TensorProduct.inductionOn with
  | tmul f v =>
    have he : (fun z => f.val z * topTest v η z) =ᵐ[MeasureTheory.volume.restrict (Ω : Set (H n))]
        (fun z => density n (evaluate Ω z ((f ⊗ₜ[ℂ] v) * includeForm Ω η))) := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
      rw [wedge_eval,evaluate_basic,topTest_apply _ _ hz,smul_mul_assoc,map_smul,smul_eq_mul]
    have hi := (Bidegree.regular_integrable MeasureTheory.volume (coefficient_integrable f)
      (topTest v η)).restrict (s := (Ω : Set (H n)))
    refine ⟨hi.congr he,?_⟩
    rw [asCurrent,TensorProduct.map_tmul,LinearMap.id_apply,action_pure,smoothDistr_integral]
    exact integral_congr_ae he
  | add v w hv hw =>
    simp only [add_mul,map_add,LinearMap.add_apply,hv.2,hw.2]
    exact ⟨hv.1.add hw.1,(integral_add hv.1 hw.1).symm⟩

/-- Exterior multiplication of scalar forms with no bidegree restriction. -/
def wedge (α β : P.BaseForm ⊤) : P.BaseForm ⊤ where
  val a := α.val a * β.val a
  change a b ha hb e := by
    rw [map_mul,← α.change a b ha hb e,← β.change a b ha hb e]

theorem chart_integral (v : P.RealForms ⊤ k) (ha : Carried α K) (hk : IsCompact K)
    (hs : K ⊆ a.base) :
    localAction (includeSmooth P k v) a (read a α) =
      ∫ z in (a.domain : Set (H a.dim)),
        density _ (evaluate a.domain z (read a (wedge (P.asBase v) α))) := by
  have h := (smooth_integral (v.val ⟨a,le_top⟩) (retractTest a.domain (read a α))).2
  rw [carried_test a ha hk hs] at h
  exact h

end ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing