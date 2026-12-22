module

public import ANNSUedaBridge.CenterAtlas

/-! # ANNS IV.6.13. Second countability on the center is automatic. -/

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


open Line.InfinitesimalLayer
namespace Center
set_option Elab.async false
set_option maxHeartbeats 420000
variable {J : Type} {Ω : Set X} {U V : Opens C} {m n : ℕ}


open Oka.Stein
open Oka.AnalyticSheaf (in_coordinates holNear_of_open chart_inverse_tendsto)

variable (p : C)

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem second_countable (hc : IsCompact C) : SecondCountableTopology C := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let V : C → Set C := fun q => window q
  have hv (q : C) : IsOpen (V q) := (window q).isOpen
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover V hv (fun q _ =>
    mem_iUnion.mpr ⟨q,mem_chart_source _ _⟩)
  let _ (q : S) : SecondCountableTopology (V q.val) := (embeds q.val).secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U := fun q : S => V q.val)
    (fun q => hv q.val) (eq_univ_of_forall fun x => ?_)
  obtain ⟨q,hq⟩ := mem_iUnion.mp (hS (mem_univ x))
  obtain ⟨hq',hx⟩ := mem_iUnion.mp hq
  exact mem_iUnion.mpr ⟨⟨q,hq'⟩,hx⟩

end Center

end
end ANNS.ChapterIV.SmoothCurve
