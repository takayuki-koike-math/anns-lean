module

public import ANNS.ChapterIII.NadelSmoothCut
public import ANNS.ChapterIII.VanishingProduct
public import ANNS.ChapterIII.LeviConjugate

/-! # ANNS III.2.134. Wirtinger product rule on and off the support -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge CauchyRiemann
open Bundle
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
open Bidegree Bidegree.WithFrame DisplayProbe
open scoped TensorProduct
variable {U : Opens X} {χ : X → ℝ} {a : P.Inside ⊤}

open Wirtinger

theorem db_read {w : X → ℂ} (hw : P.SmoothOn ⊤ w) (a : P.Inside ⊤)
    (z : a.val.domain) (i : Fin a.val.dim) :
    (partialOp (direction a.val.domain) .anti i (hw.read a)).val z =
      Db (w ∘ a.val.e.symm) z (OneOne.e i) := by
  rw [partial_anti i _ z.property]
  exact Levi.Db_congr ((a.val.domain.isOpen.eventually_mem z.property).mono
    fun _ hz ↦ hw.read_eq a hz) _

theorem db_cut (hχ : A.RealCOn ∞ χ univ) (ht : tsupport χ ⊆ U)
    (s : A.Ring U) (a : P.Inside ⊤) (z : a.val.domain) (v : H a.val.dim) :
    Db (cut χ (Atlas.extend s) ∘ a.val.e.symm) z v =
      Atlas.extend s (a.val.e.symm z) *
        Db ((fun y ↦ (χ y : ℂ)) ∘ a.val.e.symm) z v := by
  by_cases hy : a.val.e.symm z ∈ tsupport χ
  · have hc := (coords_cut hχ a z.property).differentiableAt (by simp)
    have hf := (coords_section s a z.property (ht hy)).differentiableAt
    unfold cut
    simp only [Function.comp_def] at *
    rw [Levi.Db_mul hc (hf.restrictScalars ℝ),Db_holomorphic hf,mul_zero,add_zero,mul_comm]
  have he : ((fun y ↦ (χ y : ℂ)) ∘ a.val.e.symm) =ᶠ[𝓝 (z : H a.val.dim)] fun _ ↦ 0 := by
    filter_upwards [(a.val.e.continuousAt_symm z.property.1).eventually
      (notMem_tsupport_iff_eventuallyEq.mp hy)] with y he
    simp [show χ (a.val.e.symm y) = 0 from he]
  rw [Levi.Db_congr (cut_vanish (a := a) z.property hy _) v,Levi.Db_congr he v,
    Db_holomorphic (differentiableAt_const _),mul_zero]

theorem db_one {y : X} (he : ∀ᶠ w in 𝓝 y,χ w = 1)
    (a : P.Inside ⊤) (z : a.val.domain) (hy : a.val.e.symm z = y) (v : H a.val.dim) :
    Db ((fun w ↦ (χ w : ℂ)) ∘ a.val.e.symm) z v = 0 := by
  subst y
  have ht : ((fun w ↦ (χ w : ℂ)) ∘ a.val.e.symm) =ᶠ[𝓝 (z : H a.val.dim)] fun _ ↦ 1 := by
    filter_upwards [(a.val.e.continuousAt_symm z.property.1).eventually he] with w hw
    simp [hw]
  rw [Levi.Db_congr ht,Db_holomorphic (differentiableAt_const _)]

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
