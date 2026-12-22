module

public import ANNS.ChapterIII.ToroidalGroup

/-! # ANNS III.2.202. The complex group law in the original holomorphic coordinates -/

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

variable (R : Windows a) (θ : ℝ)

def plus (z w : Space R θ) : Space R θ :=
  groupModel R θ ((groupModel R θ).symm z + (groupModel R θ).symm w)

def inverse (z : Space R θ) : Space R θ :=
  groupModel R θ (-(groupModel R θ).symm z)

theorem plus_lift (x y : E) :
    plus R θ (proj R θ x) (proj R θ y) = proj R θ (x+y) := by
  simp only [plus,← model_mk,Homeomorph.symm_apply_apply,map_add]

theorem inverse_lift (x : E) :
    inverse R θ (proj R θ x) = proj R θ (-x) := by
  simp only [inverse,← model_mk,Homeomorph.symm_apply_apply,map_neg]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem plus_good (b : Space R θ → V) (x y : E)
    (h : (structureAtlas R θ).Good b (plus R θ (proj R θ x) (proj R θ y))) :
    AnalyticAt ℂ (fun z : E × E => b (plus R θ (proj R θ z.1) (proj R θ z.2))) (x,y) := by
  simp only [plus_lift] at h ⊢
  have he : AnalyticAt ℂ (fun z : E × E => z.1 + z.2) (x,y) := analyticAt_fst.add analyticAt_snd
  exact ((good_proj R θ b _).mp h).comp (f:=fun z : E × E => z.1 + z.2) he

theorem inverse_good (b : Space R θ → V) (x : E)
    (h : (structureAtlas R θ).Good b (inverse R θ (proj R θ x))) :
    (structureAtlas R θ).Good (b ∘ inverse R θ) (proj R θ x) := by
  rw [inverse_lift,good_proj] at h
  rw [good_proj]
  apply (h.comp (f:=fun z => -z) analyticAt_id.neg).congr
  filter_upwards with z
  simp only [comp_apply,inverse_lift]

/-- A connected quotient by a discrete period group, whose only
global holomorphic functions are constant. The operations in the
logarithm charts are certified by `plus_good` and `inverse_good`. -/
def IsToroidal : Prop :=
  ConnectedSpace (Space R θ) ∧ IsDiscrete ((periods a θ).range : Set E) ∧
    IsAddQuotientCoveringMap (proj R θ) (periods a θ).range ∧
    ∀ b : Space R θ → ℂ,(∀ z,(structureAtlas R θ).Good b z) → ∃ c,∀ z,b z = c

theorem toroidal {θ : ℝ} (h : Irrational θ) : IsToroidal R θ :=
  ⟨connected R θ,discrete R θ,covering R θ,fun _ => no_functions R h⟩

end ANNS.ChapterIII.Kazama.Toroidal
