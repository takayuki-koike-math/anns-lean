module

public import ANNSUedaBridge.AmbientLocal

/-! # ANNS IV.6.10. Composition on the stalk of analytic germs. -/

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


open ANNS.ChapterIV.GermCohomology
namespace AnalyticGerm
variable {x : X} {D : Set X} {f : X → ℂ} {z : ℂ} {U : Opens C}

theorem representative (a : Stalk x) :
    ∃ (W : Set X) (ho : IsOpen W) (hx : x ∈ W) (f : X → ℂ)
      (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f W), a = Main.scalarPointGerm W ho f hf x hx := by
  obtain ⟨g,hg,hh⟩ := a.property
  rw [nhdsSet_singleton] at hh
  obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp hh
  exact ⟨W,ho,hx,g,fun _ h => (hW h).contMDiffWithinAt,Subtype.ext hg.symm⟩

def post (a : Stalk x) (g : ℂ → ℂ) (h : AnalyticAt ℂ g (eval x a)) : Stalk x := by
  refine ⟨Filter.Germ.map g a.val,?_⟩
  obtain ⟨D,ho,hx,f,hf,rfl⟩ := representative a
  refine ⟨g ∘ f,rfl,?_⟩
  rw [nhdsSet_singleton]
  change AnalyticAt ℂ g (f x) at h
  filter_upwards [ho.mem_nhds hx,(hf.continuousOn.continuousAt
    (ho.mem_nhds hx)).eventually h.eventually_analyticAt] with y hy h'
  exact h'.contDiffAt.contMDiffAt.comp y (hf.contMDiffAt (ho.mem_nhds hy))

theorem post_eval (a : Stalk x) (g : ℂ → ℂ) (h : AnalyticAt ℂ g (eval x a)) :
    eval x (post a g h) = g (eval x a) := by
  obtain ⟨D,ho,hx,f,hf,rfl⟩ := representative a
  rfl

theorem post_def (ho : IsOpen D) (hx : x ∈ D)
    (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f D) (g : ℂ → ℂ) (h : AnalyticAt ℂ g (f x)) :
    (post (Main.scalarPointGerm D ho f hf x hx) g h).val =
      ((g ∘ f) : Filter.Germ (𝓝ˢ ({x} : Set X)) ℂ) := rfl

end AnalyticGerm

end
end ANNS.ChapterIV.SmoothCurve
