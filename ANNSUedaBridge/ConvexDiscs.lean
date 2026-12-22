module

public import ANNSUedaBridge.ConvexFlat

/-! # ANNS V.3.6. Local holomorphic disc families at the boundary. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterV.Pseudoconvexity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open TopologicalSpace Metric
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open Cartan Cartan.Boundary
variable {X E : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {Z U W : Set X} {x : X} {n : ℕ} {z : ℂ} {r : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)

variable {G : ℂ × ℝ → X}

/-- A local family, with no domain condition on the negative side of the parameter. -/
def Discs (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    (U : Set X) (G : ℂ × ℝ → X) (z : ℂ) : Prop :=
  ∀ᶠ p in 𝓝 (z,(0 : ℝ)), ContinuousAt G p ∧
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ (fun w : ℂ => G (w,p.2)) p.1 ∧
    (0 ≤ p.2 → p ≠ (z,0) → G p ∈ U)

theorem Discs.limit (h : Discs E U G z) :
    Tendsto (fun s : ℝ => G (z,s)) (𝓝[>] 0) (𝓝 (G (z,0))) ∧ G (z,0) ∈ closure U := by
  have ht : Tendsto (fun s : ℝ => (z,s)) (𝓝[>] 0) (𝓝 (z,0)) :=
    (continuousAt_const.prodMk continuousAt_id).continuousWithinAt
  refine ⟨h.self_of_nhds.1.tendsto.comp ht,
    mem_closure_of_tendsto (h.self_of_nhds.1.tendsto.comp ht) ?_⟩
  filter_upwards [ht.eventually h,self_mem_nhdsWithin] with s hs he
  exact hs.2.2 (le_of_lt he) (fun e => (ne_of_gt he) (congrArg Prod.snd e))

theorem Discs.map {e : X → H n} {V : Opens (H n)}
    (h : Discs E U G z)
    (he : ∀ᶠ x in 𝓝 (G (z,0)), ContMDiffAt Iₑ 𝓘(ℂ,H n) ∞ e x)
    (hm : ∀ᶠ x in 𝓝 (G (z,0)), x ∈ U ↔ e x ∈ V) :
    Discs (H n) (V : Set (H n)) (e ∘ G) z := by
  have ht := h.self_of_nhds.1
  filter_upwards [h,ht.eventually he,ht.eventually hm] with p hp ha hb
  exact ⟨ha.continuousAt.comp hp.1,ha.comp p.1 hp.2.1,fun hs hn =>
    hb.mp (hp.2.2 hs hn)⟩

theorem analytic {g : ℂ → H n} (h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,H n) ∞ g z) :
    AnalyticAt ℂ g z := by
  have hc : ContDiffAt ℂ 1 g z := (contMDiffAt_iff_contDiffAt.mp h).of_le (by simp)
  exact DifferentiableOn.analyticAt (s := {w | ContDiffAt ℂ 1 g w})
    (fun _ hw => (show ContDiffAt ℂ 1 g _ from hw).differentiableAt (by simp)
      |>.differentiableWithinAt) (hc.eventually (by simp))

end
end ANNS.ChapterV.Pseudoconvexity
