module

public import ANNS.ChapterIII.NadelSmoothCut

/-! # ANNS III.2.134. Compact top forms with a prescribed scalar coefficient -/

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

open Bidegree.FiberHodge Bidegree.WithFrame.Connection
variable {w : X → ℂ} {K : Set X}

def slotForm (hw : P.SmoothOn ⊤ w) (a : P.Inside ⊤) :
    P.Form a.val.base a.val.dim 0 :=
  let v : Column a.val.domain 1 := fun j ↦
    hw.read a ⊗ₜ[ℂ] DisplayProbe.unit (canonicalSlot a.val.dim) j
  have hv : TypedColumn a.val.dim 0 v := fun j ↦ by
    unfold v DisplayProbe.unit
    rw [Pi.single_apply]
    split
    · exact pure_mem _ _ _
    · rw [TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
  ⟨(a.val.fromColumn v).val,(a.val.fromColumn v).property,fun b hb ↦
    b.transform_degree a.val hb hv⟩

theorem slot_point (hw : P.SmoothOn ⊤ w) {y : X} (hy : y ∈ a.val.base) (j : Fin 1) :
    Form.point (slotForm hw a) a.val y j =
      w y • DisplayProbe.unit (canonicalSlot a.val.dim) j := by
  rw [Form.point_eq _ _ le_rfl hy,slotForm,Display.atPoint,a.val.fromColumn_apply,
    evaluate_basic,hw.read_eq a (a.val.to_domain hy),a.val.e.left_inv (a.val.source hy)]

theorem exists_slot_test (hw : P.SmoothOn ⊤ w) (a : P.Inside ⊤)
    (hk : IsCompact K) (hcl : IsClosed K) (ha : K ⊆ a.val.base)
    (hw' : ∀ y ∉ K, w y = 0) :
    ∃ v : Tests P a.val.dim 0, Supported v.val K ∧
      ∀ j, v.val.val a j = hw.read a ⊗ₜ[ℂ] DisplayProbe.unit (canonicalSlot a.val.dim) j := by
  have hv (y) (hy : y ∈ a.val.base) (hn : y ∉ K) (j : Fin 1) :
      Form.point (slotForm hw a) a.val y j = 0 := by
    rw [slot_point hw hy,hw' y hn,zero_smul]
  obtain ⟨v,hs,he⟩ := extend_display a (slotForm hw a) hk hcl ha hv
  refine ⟨v,hs,fun j ↦ ?_⟩
  apply Bidegree.evaluate_ext
  intro z hz
  rw [evaluate_basic,hw.read_eq a hz]
  exact (he ⟨z,hz⟩ j).trans (slot_point hw (a.val.from_domain hz) j)

theorem slot_values (hw : P.SmoothOn ⊤ w) {v : Tests P a.val.dim 0}
    (hv : ∀ j, v.val.val a j =
      hw.read a ⊗ₜ[ℂ] DisplayProbe.unit (canonicalSlot a.val.dim) j)
    (z : a.val.domain) :
    values v.val a z = w (a.val.e.symm z) • DisplayProbe.unit (canonicalSlot a.val.dim) := by
  funext j
  change Bidegree.evaluate _ _ (v.val.val a j) = _
  rw [hv,evaluate_basic,hw.read_eq a z.property]
  rfl

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
