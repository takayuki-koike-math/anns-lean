module

public import ANNS.ChapterI.RotateGluing

/-! # I.7.33 — a continuous U(1) gauge after forgetting the flat structure
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.AlgebraicTopology.CircleSuspension

open ANNS.CousinData ANNS.CousinData.Flat

def angle (i x : Circle) : ℝ :=
  if h : x ∈ frames.U i then
    realModel.symm (frames.universalDatum.chartLift i (⟨x,h⟩,1)) else 0

theorem angle_lift (i : Circle) (x : frames.U i) :
    lift (angle i x) = frames.universalDatum.chartLift i (x,1) := by
  rw [angle,dite_eq_left x.property]
  exact realModel.apply_symm_apply _

theorem angle_on (i : Circle) : ContinuousOn (angle i) (frames.U i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have e : (frames.U i).domRestrict (angle i) =
      fun x ↦ realModel.symm (frames.universalDatum.chartLift i (x,1)) :=
    funext fun x ↦ dite_eq_left x.property
  rw [e]
  exact realModel.symm.continuous.comp
    ((frames.universalDatum.continuous_chartLift i).comp (continuous_id.prodMk continuous_const))

def phase (θ : ℝ) (i x : Circle) : Circle := circleCover (θ * angle i x)

theorem phase_on (θ : ℝ) (i : Circle) : ContinuousOn (phase θ i) (frames.U i) :=
  circleCover_covering.continuous.comp_continuousOn (continuousOn_const.mul (angle_on i))

theorem coords_chart (θ : ℝ) (i : Circle) (x : frames.U i) (v : ℂ) :
    coords θ ((datum θ).chartLift i (x,v)) = (x.val,phase θ i x • v) := by
  have he : glue θ (angle i x,v) = (datum θ).chartLift i (x,v) := by
    change frames.associate (rotation θ) (lift (angle i x),v) = _
    rw [angle_lift,frames.associate_chart,
      show (1 : PathAtlas.Deck (1 : Circle)).ofTopology = 1 from rfl,map_one,one_smul]
  rw [← he,coords_glue]
  have hx : circleCover (angle i x) = x.val := by
    rw [← lift_proj,angle_lift]
    rfl
  exact Prod.ext hx rfl

theorem coords_over (θ : ℝ) (z : Line θ) : (coords θ z).1 = (datum θ).projection z := by
  obtain ⟨p,rfl⟩ := (glue_quotient θ).surjective z
  rw [coords_glue]
  exact (lift_proj p.1).symm

def changes (θ φ : ℝ) : Change (datum θ) (datum φ) Circle where
  W := frames.U
  opened := frames.opened
  cover := frames.cover
  l := id
  r := id
  left _ := Subset.rfl
  right _ := Subset.rfl
  ψ i x := (phase φ i x)⁻¹ * phase θ i x
  cont i := (phase_on φ i).inv.mul (phase_on θ i)

theorem remark_7_33_ordinary (θ φ : ℝ) :
    (line θ).space.atlas.Isomorphic (line φ).space.atlas := by
  refine ⟨(coords θ).trans (coords φ).symm,?_,changes θ φ,?_⟩
  · intro z
    change (datum φ).projection ((coords φ).symm (coords θ z)) = (datum θ).projection z
    rw [← coords_over,Homeomorph.apply_symm_apply,coords_over]
  · intro i x hx v
    let y : frames.U i := ⟨x,hx⟩
    change (coords φ).symm (coords θ ((datum θ).chartLift i (y,v))) =
      (datum φ).chartLift i (y,((phase φ i x)⁻¹ * phase θ i x) • v)
    apply (coords φ).injective
    rw [Homeomorph.apply_symm_apply,coords_chart,coords_chart,← mul_smul]
    change (x,phase θ i x • v) = (x,(phase φ i x * ((phase φ i x)⁻¹ * phase θ i x)) • v)
    rw [mul_inv_cancel_left]

/-- A concrete pair separating the two equivalence relations. -/
theorem remark_7_33_strict :
    (line 0).space.atlas.Isomorphic (line (1/2)).space.atlas ∧
      ¬ (line 0).Isomorphic (line (1/2)) := by
  refine ⟨remark_7_33_ordinary _ _,?_⟩
  rw [remark_7_33_flat,circleCover_eq_iff]
  rintro ⟨m,hm⟩
  have h : -1 < m ∧ m < 0 := by
    exact_mod_cast (by constructor <;> linarith : (-1 : ℝ) < m ∧ (m : ℝ) < 0)
  omega

end ANNS.AlgebraicTopology.CircleSuspension
