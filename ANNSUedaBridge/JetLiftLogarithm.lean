module

public import ANNSUedaBridge.JetLiftLeading

/-! # ANNS IV.8.3. The actual zero-constant logarithm as a holomorphic germ. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

namespace NormalLog

def tail := dslope (dslope Complex.log 1) 1

theorem regular : AnalyticAt ℂ tail 1 :=
  ((analyticAt_clog Complex.one_mem_slitPlane).dslope 1).dslope 1

theorem expansion (z : ℂ) : Complex.log z - (z-1) = (z-1)^2 * tail z := by
  have h := sub_smul_dslope Complex.log 1 z
  have k := sub_smul_dslope (dslope Complex.log 1) 1 z
  rw [smul_eq_mul,Complex.log_one,sub_zero] at h
  rw [smul_eq_mul,dslope_same,Complex.deriv_log Complex.one_mem_slitPlane, inv_one] at k
  unfold tail
  linear_combination -h - (z-1)*k

variable {V : Set X} {x : X} {f : X → ℂ}

def compose (ho : IsOpen V) (hx : x ∈ V)
    (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f V) (h1 : f x = 1)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 1) : Stalk x :=
  HolomorphicAlong.ofFun 𝓘(ℂ,ℂ × ℂ) (g ∘ f) (by
    rw [nhdsSet_singleton]
    rw [← h1] at hg
    filter_upwards [ho.mem_nhds hx,
      (hf.continuousOn.continuousAt (ho.mem_nhds hx)).eventually
        hg.eventually_analyticAt] with y hy ha
    exact ha.contDiffAt.contMDiffAt.comp y (hf.contMDiffAt (ho.mem_nhds hy)))

theorem remainder (ho : IsOpen V) (hx : x ∈ V)
    (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f V) (h1 : f x = 1) :
    compose ho hx hf h1 (analyticAt_clog Complex.one_mem_slitPlane) -
      (Main.scalarPointGerm V ho f hf x hx - 1) =
      (Main.scalarPointGerm V ho f hf x hx - 1)^2 * compose ho hx hf h1 regular := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  exact Eventually.of_forall fun y => expansion (f y)

end NormalLog

end
end ANNS.ChapterIV.SmoothCurve
