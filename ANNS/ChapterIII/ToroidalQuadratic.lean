module

public import ANNS.ChapterIII.ToroidalGenerators

/-! # ANNS III.2.202. Symmetric linear parts are the difference of one quadratic form up to constants -/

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

theorem expand (L : Lin) (x : E) : L x = x.1 / τ * L p₁ + x.2 / τ * L p₂ := by
  have e : x = (x.1 / τ) • p₁ + (x.2 / τ) • p₂ := by
    rw [coordinate₁,coordinate₂]
    simp [Prod.smul_mk,Prod.mk_add_mk,div_mul_cancel₀ _ τ_ne_zero]
  conv => lhs; rw [e]
  rw [map_add,map_smul,map_smul]; rfl

def quad (B C : Lin) (x : E) := (x.1 / τ * B x + x.2 / τ * C x) / 2

theorem quad_hol (B C : Lin) : Holomorphic (quad B C) := fun x =>
  ((((analyticAt_fst.div_const).mul (B.analyticAt x)).add
    ((analyticAt_snd.div_const).mul (C.analyticAt x))).div_const)

theorem quad_diff {B C L : Lin} {y : E}
    (h : B p₂ = C p₁) (hb : B y = L p₁) (hc : C y = L p₂) (x : E) :
    quad B C (x+y) - quad B C x = L x + quad B C y := by
  have i : y.1 / τ * B x + y.2 / τ * C x = L x := by
    rw [expand L x,← hb,← hc,expand B y,expand C y,expand B x,expand C x,h]
    ring
  have j : x.1 / τ * B y + x.2 / τ * C y = L x := by rw [hb,hc,← expand]
  simp only [quad,Prod.fst_add,Prod.snd_add,map_add]
  linear_combination i/2 + j/2

namespace Summand

variable (w : Summand (periods a θ))

theorem gauge_of_linear (L : Lattice → Lin)
    (h : ∀ k x,w.value k x = L k x + w.value k 0) : w.ConstantGauge := by
  have e (k l : Lattice) : L k (periods a θ l) = L l (periods a θ k) := by
    have m := w.comm k l 0
    rw [zero_add,zero_add,h k (periods _ _ _),h l (periods _ _ _),
      add_sub_cancel_right,add_sub_cancel_right] at m
    exact m
  have i : periods a θ e₁ = p₁ := vert _
  have j : periods a θ e₂ = p₂ := vert _
  let B := L e₁
  let C := L e₂
  have symm : B p₂ = C p₁ := by rw [← i,← j]; exact e _ _
  apply w.gauge_iff.mpr
  refine ⟨_,quad_hol B C,fun k x => ?_⟩
  have hb : B (periods a θ k) = L k p₁ := by rw [← i]; exact e _ _
  have hc : C (periods a θ k) = L k p₂ := by rw [← j]; exact e _ _
  have z : quad B C 0 = 0 := by simp [quad]
  simp only [adjust,quad_diff symm hb hc,zero_add,z]
  rw [h k x]
  abel
end Summand

end ANNS.ChapterIII.Kazama.Toroidal
