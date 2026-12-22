module

public import ANNS.ChapterIII.OhsawaStarCharge

/-! # ANNS III.2.192. Passing the star operation and pointwise norms to the Hilbert limit. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)] {P : Presentation A V 1}
variable {b : A.Pure n} (g : Fundamental.Metric b) {h k : P.Metric}
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
variable {M c : ℝ}
variable {χ : X → ℝ}
local notation "L₀" => ProductBundle.bundle A 1
open Atlas Atlas.Pure

variable {i j : ℕ} {a : ℕ → Tests P p q}
    {u : L2Forms g h p q} {v : L2Forms g h i j}

theorem star_limit (e : n-q = i) (f : n-p = j)
    (t : Tendsto (fun l => embed g h p q (a l)) atTop (𝓝 u)) :
    ∃ v : L2Forms g h i j, Tendsto
      (fun l => embed g h i j (starTest g P p q e f (a l))) atTop (𝓝 v) ∧ ‖v‖ = ‖u‖ := by
  have hc : CauchySeq (fun l => embed g h i j (starTest g P p q e f (a l))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,w⟩ := Metric.cauchySeq_iff.mp t.cauchySeq ε hε
    refine ⟨N,fun m hm l hl => ?_⟩
    rw [dist_eq_norm,← map_sub,← map_sub (starTest g P p q e f) (a m) (a l),star_embed,map_sub,← dist_eq_norm]
    exact w m hm l hl
  obtain ⟨v,s⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v,s,tendsto_nhds_unique ?_ t.norm⟩
  simpa only [star_embed] using s.norm

theorem star_norm_ae (e : n-q = i) (f : n-p = j)
    (t : Tendsto (fun l => embed g h p q (a l)) atTop (𝓝 u))
    (s : Tendsto (fun l => embed g h i j (starTest g P p q e f (a l))) atTop (𝓝 v)) :
    ∀ᵐ x ∂dV g, ‖sectionOf g h v x‖ = ‖sectionOf g h u x‖ := by
  obtain ⟨σ,hs,r⟩ := subsequence_ae g h t (sectionOf_rep g h u)
  obtain ⟨τ,ht,w⟩ := subsequence_ae g h
    (a := fun l => starTest g P p q e f (a (σ l)))
    (s.comp hs.tendsto_atTop) (sectionOf_rep g h v)
  filter_upwards [r,w] with x hx hy
  refine tendsto_nhds_unique ?_ (hx.norm.comp ht.tendsto_atTop)
  simpa only [Function.comp_def,star_fibre] using hy.norm

end ANNS.ChapterIII.Ohsawa.Hartogs


