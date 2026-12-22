module

public import ANNS.ChapterIII.ToroidalGauge

/-! # ANNS III.2.202. Holomorphic local frames for a cocycle pulled back to affine space -/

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

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ComplexGeometry ComplexTangent ComplexGeometry.AnalyticGeometry HolBundle
open Picard (Classes Z O c1 picIso c1_iff toPic)
attribute [local instance] OrderedCech.has_ext


namespace Multipliers
variable {X : Type} [TopologicalSpace X] {B : Atlas X} {I J : Type} {U : I → Opens X}
  {V : J → Opens X} {W D : Opens X} {z : X}
open FiberExpansion


theorem Cycle.trivialize (C : Cycle B U) (hu : iSup U = ⊤)
    (h : Subsingleton (B.units.H 1)) :
    ∃ s : I → X → ℂ, (∀ i,On B (U i) (s i)) ∧
      ∀ i j x,x ∈ U i → x ∈ U j → s j x = C.t i j x * s i x := by
  have e := degree_one_inj B.units hu
    (h.elim (kappa B.units 1 hu (cl C.form C.closed)) (kappa B.units 1 hu 0))
  obtain ⟨w,hw⟩ := (cl_zero_iff _ _).mp e
  refine ⟨vertex w,vertex_on w,fun i j x hi hj => ?_⟩
  let W := U i ⊓ U j
  let z : W := ⟨x,hi,hj⟩
  have r := congrArg (fun a => edge B.units.obj U a i j (show W ≤ _ from inf_le_left)
    inf_le_right) hw
  dsimp only [d] at r
  rw [delta_zero,sub_eq_iff_eq_add] at r
  have q := congrArg (fun u : UnitAt B W => atPt u z) r
  rw [at_add,vertex_val,C.read,vertex_val] at q
  exact q

def pairChart : whole 2 ≃ₜ E where
  toFun x := coords x.val
  invFun x := ⟨coords.symm x,trivial⟩
  left_inv x := Subtype.ext (coords.symm_apply_apply x.val)
  right_inv x := coords.apply_symm_apply x
  continuous_toFun := coords.continuous.comp continuous_subtypeVal
  continuous_invFun := coords.symm.continuous.subtype_mk _

theorem pair_good (b : whole 2 → ℂ) (z : whole 2) :
    (affine 2).Good b z ↔ AnalyticAt ℂ (b ∘ pairChart.symm) (pairChart z) := by
  let F (v : H 2) := b ⟨v,trivial⟩
  rw [Atlas.domain_iff (u:=F) (fun _ => rfl)]
  constructor
  · intro h
    have l : AnalyticAt ℂ F (coords.symm (pairChart z)) := by
      change AnalyticAt ℂ F (coords.symm (coords z.val))
      rwa [coords.symm_apply_apply]
    exact l.comp (coords.symm.analyticAt _)
  intro h
  have hd : AnalyticAt ℂ (b ∘ pairChart.symm) (coords z.val) := h
  apply (hd.comp (coords.analyticAt z.val)).congr
  filter_upwards with v
  exact congrArg b (Subtype.ext (coords.symm_apply_apply v))

end Multipliers

end ANNS.ChapterIII.Kazama.Toroidal
