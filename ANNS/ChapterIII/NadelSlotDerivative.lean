module

public import ANNS.ChapterIII.NadelSlotTest
public import ANNS.ChapterIII.NadelCutDerivative

/-! # ANNS III.2.134. The differential in the canonical frame, including its support near the center -/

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
variable {w : X → ℂ}

/-- Identification in the chosen display. -/
def Reads (hw : P.SmoothOn ⊤ w) (a : P.Inside ⊤) (v : Tests P a.val.dim 0) : Prop :=
  ∀ j, v.val.val a j = hw.read a ⊗ₜ[ℂ] DisplayProbe.unit (canonicalSlot a.val.dim) j

variable [T2Space X]

theorem Reads.dbar {hw : P.SmoothOn ⊤ w}
    {v : Tests P a.val.dim 0} (hv : Reads hw a v) (z : a.val.domain) (j : Fin 1) :
    values (testD P a.val.dim 0 v).val a z j = ∑ i : Fin a.val.dim,
      Db (w ∘ a.val.e.symm) z (OneOne.e i) •
        (basisGen .anti i * DisplayProbe.unit (canonicalSlot a.val.dim) j) := by
  change Bidegree.evaluate _ _ (onForms a.val.domain .anti (v.val.val a j)) = _
  simp only [hv j,onForms,derivative,derive_simple,map_sum,evaluate_basic,db_read]

omit [T2Space X] in
theorem of_cutoff (P : Presentation A V 1) (hχ : A.RealCOn ∞ χ univ) :
    P.SmoothOn ⊤ (fun y ↦ (χ y : ℂ)) :=
  fun a _ hz ↦ (coords_cut hχ a hz).contDiffWithinAt

theorem Reads.dbar_cut {hχ : A.RealCOn ∞ χ univ} {ht : tsupport χ ⊆ U}
    {s : A.Ring U} {v u : Tests P a.val.dim 0}
    (hv : Reads (cut_smooth P hχ ht s) a v) (hu : Reads (of_cutoff P hχ) a u)
    (z : a.val.domain) :
    values (testD P a.val.dim 0 v).val a z = Atlas.extend s (a.val.e.symm z) •
      values (testD P a.val.dim 0 u).val a z := by
  funext j
  rw [Pi.smul_apply,hv.dbar,hu.dbar,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [db_cut hχ ht,smul_smul]

theorem Reads.dbar_zero {hχ : A.RealCOn ∞ χ univ}
    {u : Tests P a.val.dim 0} (hu : Reads (of_cutoff P hχ) a u)
    (z : a.val.domain) (he : ∀ᶠ y in 𝓝 (a.val.e.symm z), χ y = 1) :
    values (testD P a.val.dim 0 u).val a z = 0 := by
  funext j
  rw [hu.dbar]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [db_one he a z rfl,zero_smul]

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
