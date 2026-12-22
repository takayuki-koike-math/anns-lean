module

public import ANNS.ChapterIII.ToroidalPullback

/-! # ANNS III.2.202. The cyclic equation exactly detects gauge equivalence to constants -/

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

theorem exp_gen (A : Windows a) (θ : ℝ) (x : E) :
    expPair (x + generator a θ) = twist a (phase θ) (expPair x) := by
  simpa only [one_smul,iter_one] using translate A θ x 1

theorem pull_reduced (A : Windows a) (θ : ℝ) (h : AnalyticOnNhd ℂ f Ω) :
    (pull A θ h).ConstantGauge ↔ Reduced a (phase θ) f := by
  constructor
  · rintro ⟨H,c,hH,e⟩
    let L := linearPart c
    have hol (x : E) : AnalyticAt ℂ (fun z => H z + L z) x :=
      (hH x).add (L.analyticAt _)
    have perH (x : E) (k : Index) : H (x + per k) + L (x + per k) = H x + L x := by
      have j := e (v k) x
      rw [pull_vert,vert] at j
      rw [map_add,show L (per k) = _ from linear_vert c k]
      linear_combination -j
    obtain ⟨b,hb,hv⟩ := descends hol perH
    refine ⟨b,c (r 1) - L (generator a θ),hb,fun x hx => ?_⟩
    obtain ⟨y,rfl⟩ := (show ∃ y, x = expPair y from ⟨_,(exp_log hx).symm⟩)
    have j := e (r 1) y
    rw [pull_one,hori_one] at j
    rw [← exp_gen A θ,hv,hv,map_add,j]
    abel
  rintro ⟨g,c,hg,h⟩
  have hi (x : E) : AnalyticAt ℂ (g ∘ expPair) x :=
    (hg _ (exp_mem x)).comp (exp_analytic x)
  apply (pull A θ _).gauge_iff.mpr
  refine ⟨_,hi,fun k x => ?_⟩
  have e (y : E) : ((pull A θ ‹AnalyticOnNhd ℂ f Ω›).adjust _ hi).value k y = k.2 • c := by
    change sumOrbit a (phase θ) f k.2 (expPair y) -
      (g (expPair (y + periods a θ k)) - g (expPair y)) = _
    rw [exp_periods A θ,iter_coboundary A (phase_norm θ) h k.2 (exp_mem y),add_sub_cancel_left]
  exact (e x).trans (e 0).symm

namespace Summand
variable (w : Summand (periods a θ))

def restrict : Summand per where
  value k x := w.value (v k) x
  hol k x := w.hol _ x
  add k l x := by
    have e : v (k + l) = v k + v l := Prod.ext rfl (zero_add _).symm
    rw [e,w.add,vert]

theorem normalized : ∃ H, ∃ hH : ∀ x, AnalyticAt ℂ H x,
    ∀ k x, (w.adjust H hH).value (v k) x = 0 := by
  obtain ⟨H,hH,e⟩ := w.restrict.primitive
  refine ⟨H,hH,fun k x => ?_⟩
  change w.value (v k) x - (H (x + periods a θ (v k)) - H x) = 0
  rw [vert,e]
  exact sub_self _
end Summand

end ANNS.ChapterIII.Kazama.Toroidal
