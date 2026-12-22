module

public import ANNS.ChapterIII.ToroidalHolomorphic

/-! # ANNS III.2.202. Holomorphic summands of automorphy and their gauge changes -/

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

variable {Γ : Type} [AddCommGroup Γ] {p : Γ →+ E}

/-- A holomorphic summand on the translation cover. -/
structure Summand (p : Γ →+ E) where
  value : Γ → E → ℂ
  hol : ∀ k x, AnalyticAt ℂ (value k) x
  add : ∀ k l x, value (k + l) x = value k (x + p l) + value l x

namespace Summand

variable (s : Summand p)

@[simp] theorem zero (x : E) : s.value 0 x = 0 := by
  have h := s.add 0 0 x
  rw [zero_add,map_zero,add_zero] at h
  exact (add_right_cancel (by rwa [zero_add] : 0 + s.value 0 x =
    s.value 0 x + s.value 0 x)).symm

theorem comm (k l : Γ) (x : E) :
    s.value k (x + p l) - s.value k x = s.value l (x + p k) - s.value l x := by
  have h := (s.add k l x).symm.trans ((congrArg (fun u => s.value u x)
    (add_comm k l)).trans (s.add l k x))
  linear_combination h

/-- The property tested by the summand criterion for theta groups. -/
def ConstantGauge : Prop :=
  ∃ (H : E → ℂ) (c : Γ →+ ℂ), (∀ x, AnalyticAt ℂ H x) ∧
    ∀ k x, s.value k x = H (x + p k) - H x + c k

def adjust (H : E → ℂ) (hH : ∀ x, AnalyticAt ℂ H x) : Summand p where
  value k x := s.value k x - (H (x + p k) - H x)
  hol k x := (s.hol k x).sub (((hH _).comp
    (analyticAt_id.add analyticAt_const)).sub (hH x))
  add k l x := by
    rw [s.add,map_add,add_comm (p k),← add_assoc x]
    abel

theorem gauge_iff : s.ConstantGauge ↔
    ∃ H, ∃ hH : ∀ x, AnalyticAt ℂ H x,
      ∀ k x, (s.adjust H hH).value k x = (s.adjust H hH).value k 0 := by
  constructor
  · rintro ⟨H,c,hH,h⟩
    exact ⟨H,hH,fun k x => by simp only [adjust,h,add_sub_cancel_left]⟩
  rintro ⟨H,hH,h⟩
  let c : Γ →+ ℂ := {
    toFun k := (s.adjust H hH).value k 0
    map_zero' := (s.adjust H hH).zero 0
    map_add' k l := by rw [(s.adjust H hH).add,h k (0 + _)] }
  refine ⟨H,c,hH,fun k x => ?_⟩
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp (h k x)

end Summand

end ANNS.ChapterIII.Kazama.Toroidal
