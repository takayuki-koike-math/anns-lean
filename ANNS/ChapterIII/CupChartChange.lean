module

public import ANNS.ChapterIII.CupChartIntegral
public import ANNS.ChapterIII.LocalWedgeRing

/-! # ANNS III.2, (202)–(203). Independence of chart for simplex periods -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

open Bidegree.WithFrame.Connection

variable {σ : ModelSpace p → H n} {D : Opens (H m)} {F : H n → H m}

theorem Near.shrink {W : Opens (H n)} (h : Near σ Ω) (e : MapsTo σ (simplex p) W) :
    Near σ W := by
  obtain ⟨U,o,s,r,_⟩ := h
  exact ⟨U ∩ σ ⁻¹' W,r.continuousOn.isOpen_inter_preimage o W.isOpen,
    fun _ hx => ⟨s hx,e hx⟩, r.mono inter_subset_left,fun _ hx => hx.2⟩

theorem Near.compose (h : Near σ Ω) (f : Substitution F Ω D) :
    Near (F ∘ σ) D := by
  obtain ⟨U,o,e,r,t⟩ := h
  exact ⟨U,o,e,f.smooth.comp r t,f.map.comp t⟩

theorem localIntegral_pull (h : Near σ Ω) (f : Substitution F Ω D) (η : Local D) :
    localIntegral σ (pull f η) = localIntegral (F ∘ σ) η := by
  apply setIntegral_congr_fun (simplex_isCompact p).measurableSet
  intro x hx
  have ha := (f.analytic (σ x) (h.maps hx)).differentiableAt
  have hr := ha.hasFDerivAt.restrictScalars ℝ
  have hv : vectors (F ∘ σ) x = fun i => (fderiv ℂ F (σ x)) (vectors σ x i) := by
    funext i
    rw [vectors,(hr.comp x ((h.at_point hx).differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl
  simp only [Frame.chartForm,comp_apply,hv,Frame.realize_pull]
  change Frame.realize p (evaluate Ω (σ x) (f.pullForm η)) _ = _
  rw [f.pullForm_apply _ (h.maps hx)]
  rfl

end ANNS.ChapterIII.IntersectionCup
