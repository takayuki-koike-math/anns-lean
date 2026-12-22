module

public import ANNS.ChapterIII.ToroidalCriterion

/-! # ANNS III.2.202. The quotient group and the original punctured surface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

abbrev Group (a : ℂ) (θ : ℝ) := E ⧸ (periods a θ).range
abbrev α (a : ℂ) (θ : ℝ) := QuotientAddGroup.mk' (periods a θ).range

variable (A : Windows a) (θ : ℝ)

theorem quotient_eq : α a θ x = α a θ y ↔ proj A θ x = proj A θ y := by
  rw [proj_eq_mem A θ,add_comm]
  exact QuotientAddGroup.eq

def fromGroup : Group a θ → Space A θ :=
  Quotient.lift (proj A θ) (fun _ _ h => (quotient_eq A θ).mp (Quotient.sound h))

theorem fromGroup_bij : Bijective (fromGroup A θ) := by
  constructor
  · intro v w
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective w
    exact (quotient_eq A θ).mpr
  intro v
  obtain ⟨x,rfl⟩ := proj_surj A θ v
  exact ⟨α a θ x,rfl⟩

def groupModel : Group a θ ≃ₜ Space A θ :=
  (Equiv.ofBijective (fromGroup A θ) (fromGroup_bij A θ)).toHomeomorphOfContinuousOpen
    ((QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr (proj_quotient A θ).continuous)
    (by
      intro U h
      change IsOpen (fromGroup A θ '' U)
      have e : α a θ '' (α a θ ⁻¹' U) = U :=
        image_preimage_eq U (show Surjective (α a θ) from QuotientAddGroup.mk_surjective)
      nth_rw 1 [← e]
      rw [image_image]
      exact (proj_quotient A θ).isOpenMap _
        (h.preimage (QuotientAddGroup.isQuotientMap_mk _).continuous))

theorem model_mk (x : E) : groupModel A θ (α a θ x) = proj A θ x := rfl

theorem connected : ConnectedSpace (Space A θ) :=
  (proj_surj A θ).connectedSpace (proj_quotient A θ).continuous

theorem group_hol (b : Space A θ → ℂ) :
    (∀ z, (structureAtlas A θ).Good b z) ↔
      ∀ x, AnalyticAt ℂ (b ∘ groupModel A θ ∘ α a θ) x := by
  refine ⟨fun h x => (good_proj A θ b x).mp (h _),fun h z => ?_⟩
  obtain ⟨x,rfl⟩ := proj_surj A θ z
  exact (good_proj A θ b x).mpr (h x)

theorem no_functions {θ : ℝ} (h : Irrational θ) {b : Space A θ → ℂ}
    (hb : ∀ z,(structureAtlas A θ).Good b z) : ∃ c,∀ z,b z = c := by
  have he (x : E) (k : Index) : b (proj A θ (x + per k)) = b (proj A θ x) := by
    rw [← vert (a:=a) (θ:=θ),proj_period]
  obtain ⟨F,hF,hb'⟩ := descends (f:=b ∘ proj A θ)
    (fun x => (good_proj A θ _ x).mp (hb _)) he
  have e (x : E) (hx : x ∈ Ω) : F (twist a (phase θ) x) = F x := by
    obtain ⟨v,rfl⟩ := (show ∃ v, x = expPair v from ⟨_,(exp_log hx).symm⟩)
    rw [← exp_gen A θ,hb',hb',comp_apply,comp_apply,← hori_one (a:=a) (θ:=θ),proj_period]
  obtain ⟨c,hc⟩ := unique_invariant A (phase_norm θ) (regular h) hF e
  refine ⟨c,fun z => ?_⟩
  obtain ⟨v,rfl⟩ := proj_surj A θ z
  exact (hb' v).symm.trans (hc _ (exp_mem v))

end ANNS.ChapterIII.Kazama.Toroidal
