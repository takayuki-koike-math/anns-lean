module

public import ANNSUedaBridge.Plane

/-! # ANNS V.4.6. Equivalence of the two predicates for holomorphic germs. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIII ComplexGeometry ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterV.Surface
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5700
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {Z : Set X}
    {x : X} {z : Z} {J : Type} {Ω : Set X}
    {A : System Z J Ω} {m : ℕ}

local notation "E" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

variable {e : OpenPartialHomeomorph X E} {f : X → ℂ}

theorem Bihol.admits (he : Bihol e) : (modelAtlas X).Admits (encode e) := by
  intro x hx
  rw [source] at hx
  have hc := standard x
  exact ⟨hc.regular he (mem_chart_source _ _) hx,he.regular hc hx (mem_chart_source _ _)⟩

omit [IsManifold I₂ ∞ X] in
theorem Bihol.inChart (he : Bihol e) (hx : x ∈ e.source) :
    Atlas.InChart (encode e) f x ↔ ContMDiffAt I₂ 𝓘(ℂ) ∞ f x := by
  have h₁ := he.fwd.contMDiffAt (e.open_source.mem_nhds hx)
  have h₂ := he.inv.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  change AnalyticAt ℂ ((f ∘ e.symm) ∘ pair) (pair.symm (e x)) ↔ _
  constructor
  · intro h
    have h₃ : ContDiffAt ℂ ∞ (f ∘ e.symm) (e x) := by
      have ht := (h.comp (pair.symm.analyticAt (e x))).contDiffAt (n := ∞)
      simpa only [comp_assoc,pair.self_comp_symm,comp_id] using ht
    refine ((h₃.contMDiffAt).comp x h₁).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [comp_apply,e.left_inv hy]
  intro h
  have h' : ContMDiffAt I₂ 𝓘(ℂ) ∞ f (e.symm (e x)) := by rwa [e.left_inv hx]
  have ha := scalar_analytic (h'.comp (e x) h₂).contDiffAt
  have hb : AnalyticAt ℂ (f ∘ e.symm) (pair (pair.symm (e x))) := by
    rwa [pair.apply_symm_apply]
  exact hb.comp (pair.analyticAt _)

theorem good : (modelAtlas X).Good f x ↔ ContMDiffAt I₂ 𝓘(ℂ) ∞ f x :=
  (standard x).inChart (mem_chart_source _ _)

end
end ANNS.ChapterV.Surface
