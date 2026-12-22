module

public import ANNS.ChapterIII.ToroidalReduction

/-! # ANNS III.2.202. Equivalence of the summand criterion and the cyclic difference equation -/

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

namespace Summand
variable (A : Windows a) (w : Summand (periods a θ))

theorem cyclic (h : ∀ k x,w.value (v k) x = 0) :
    ∃ f : E → ℂ,AnalyticOnNhd ℂ f Ω ∧ ∀ x,w.value (r 1) x = f (expPair x) := by
  have e (x : E) (k : Index) : w.value (r 1) (x + per k) = w.value (r 1) x := by
    have m := w.comm (r 1) (v k) x
    rw [vert,h,h,sub_self,sub_eq_zero] at m
    exact m
  obtain ⟨f,hf,hv⟩ := descends (w.hol (r 1)) e
  exact ⟨f,hf,fun x => (hv x).symm⟩

include A in
theorem is_pull (h : ∀ k x,w.value (v k) x = 0) :
    ∃ f,∃ hf : AnalyticOnNhd ℂ f Ω,w = pull A θ hf := by
  obtain ⟨f,hf,e⟩ := w.cyclic h
  let t := pull A θ hf
  have eq (n : ℤ) (x : E) : w.value (r n) x = t.value (r n) x := by
    induction n using by_step with
    | p => change w.value 0 x = t.value 0 x; rw [zero,zero]
    | e m =>
      rw [show r (m + 1) = r 1 + r m from Prod.ext (zero_add _).symm (add_comm _ _),
        w.add,t.add,e,show t.value (r 1) = _ from funext (pull_one A θ hf)]
      simp only [add_right_inj]
  have he : w.value = t.value := by
    funext k x
    rw [show k = v k.1 + r k.2 from Prod.ext (add_zero _).symm (zero_add _).symm,w.add,t.add,
      h,eq,show t.value (v k.1) = _ from funext (pull_vert A θ hf k.1)]
  refine ⟨f,hf,?_⟩
  change w = t
  exact (show ∀ w' t' : Summand (periods a θ),w'.value = t'.value → w' = t' from by
    rintro ⟨u,_,_⟩ ⟨j,_,_⟩ (e : u = j)
    subst j
    rfl) w t he

theorem adjust_gauge {H : E → ℂ} {h : ∀ x,AnalyticAt ℂ H x}
    (e : (w.adjust H h).ConstantGauge) : w.ConstantGauge := by
  obtain ⟨G,c,hG,hc⟩ := e
  refine ⟨G+H,c,fun x => (hG x).add (h x),fun k x => ?_⟩
  specialize hc k x
  simp only [adjust,Pi.add_apply] at hc ⊢
  linear_combination hc
end Summand

/-- All holomorphic summands can be made constant by adding an entire difference. -/
def AllConstant (a : ℂ) (θ : ℝ) : Prop :=
  ∀ w : Summand (periods a θ),w.ConstantGauge

theorem all_iff (A : Windows a) (θ : ℝ) : AllConstant a θ ↔ Solvable a (phase θ) := by
  refine ⟨fun h _ hf => (pull_reduced A θ hf).mp (h _),fun h w => ?_⟩
  obtain ⟨H,hH,hv⟩ := w.normalized
  obtain ⟨f,hf,e⟩ := Summand.is_pull A _ hv
  apply w.adjust_gauge (h:=hH)
  rw [e]
  exact (pull_reduced A θ hf).mpr (h f hf)

end ANNS.ChapterIII.Kazama.Toroidal
